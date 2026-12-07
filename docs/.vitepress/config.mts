import { defineConfig } from 'vitepress'
import markdownItCjkFriendly from 'markdown-it-cjk-friendly'
import { buildLeanWebUrl, buildLeanDownloadUrl } from './preludes'

// ダウンロードする .lean ファイルの名前を決める。
// 直前にある「N.M ...」形式の見出しから節番号を取り（例：2.3 → 2_3.lean）、
// 同じ節に複数のコードブロックがあるときは 2_3_2.lean, 2_3_3.lean … と連番を付ける。
// 節番号が取れないページ（はじめに など）は、ページ名（setup.lean, ch06.lean 等）にする。
function leanFileName(tokens: any[], idx: number, env: any): string {
  let base: string | null = null
  for (let i = idx - 1; i >= 0; i--) {
    if (tokens[i].type === 'heading_open' && /^h[23]$/.test(tokens[i].tag)) {
      const m = (tokens[i + 1]?.content ?? '').match(/^(\d+)\.(\d+)/)
      if (m) {
        base = `${m[1]}_${m[2]}`
        break
      }
    }
  }
  if (!base) {
    const rel: string = env?.relativePath ?? 'code.md'
    const chapter = rel.match(/(?:^|\/)(\d{2})-[^/]*\.md$/)
    base = chapter ? `ch${chapter[1]}` : rel.replace(/^.*\//, '').replace(/\.md$/, '')
  }
  const counts: Record<string, number> = (env.__leanFileCounts ??= {})
  counts[base] = (counts[base] ?? 0) + 1
  return counts[base] === 1 ? `${base}.lean` : `${base}_${counts[base]}.lean`
}

export default defineConfig({
  lang: 'ja-JP',
  title: 'プログラマのためのLean 4入門',
  description: '型のあるプログラミングからカリー＝ハワード対応・依存型・定理証明までを Lean 4 Web で手を動かしながら学ぶハンズオン教材',
  base: process.env.VITEPRESS_BASE || '/',

  themeConfig: {
    nav: [
      { text: 'ホーム', link: '/' },
      { text: 'はじめに', link: '/setup' },
      { text: '第1章から始める', link: '/chapters/01-basics' },
      { text: 'Lean 4 Web ↗', link: 'https://live.lean-lang.org/' },
    ],

    sidebar: [
      {
        text: 'はじめに',
        items: [
          { text: '教材の進め方・Lean 4 Web の使い方', link: '/setup' },
        ],
      },
      {
        text: '第1部：Lean 4 プログラミング',
        items: [
          { text: '第1章 Lean 4 の基本と型システム', link: '/chapters/01-basics' },
          { text: '第2章 代数的データ型と再帰プログラミング', link: '/chapters/02-datatypes' },
        ],
      },
      {
        text: '第2部：論理の形式化と命題論理の証明',
        items: [
          { text: '第3章 論理的な議論の形式化とは何か', link: '/chapters/03-formalization' },
          { text: '第4章 Lean における論理の形式化', link: '/chapters/04-curry-howard' },
          { text: '第5章 命題論理の証明と型推論の有難み', link: '/chapters/05-proof-terms' },
          { text: '第6章 タクティクによる対話的証明', link: '/chapters/06-tactics' },
        ],
      },
      {
        text: '第3部：依存型とプログラムの検証',
        items: [
          { text: '第7章 依存型プログラミング入門', link: '/chapters/07-dependent-types' },
          { text: '第8章 述語論理と等式の形式化', link: '/chapters/08-predicate-logic' },
          { text: '第9章 自然数の証明と構造的帰納法', link: '/chapters/09-nat-proofs' },
          { text: '第10章 リスト操作プログラムの性質の証明', link: '/chapters/10-list-proofs' },
        ],
      },
    ],

    outline: {
      label: '目次',
      level: [2, 3],
    },

    docFooter: {
      prev: '前の章',
      next: '次の章',
    },

    search: {
      provider: 'local',
    },

    footer: {
      message: 'プログラマのためのLean 4入門 — ハンズオンWeb教材',
    },
  },

  markdown: {
    config(md) {
      md.use(markdownItCjkFriendly)
      const defaultFence = md.renderer.rules.fence!
      md.renderer.rules.fence = (tokens, idx, options, env, self) => {
        const token = tokens[idx]
        const info = token.info.trim()
        // 例: ```lean play または ```lean play:myNat
        const match = info.match(/^lean4?\s+play(?::(\w+))?(.*)$/)
        if (!match) {
          return defaultFence(tokens, idx, options, env, self)
        }

        const preludeKey = match[1]
        const rest = match[2] || ''
        const originalInfo = token.info
        token.info = `lean${rest}`
        const rendered = defaultFence(tokens, idx, options, env, self)
        token.info = originalInfo

        const url = buildLeanWebUrl(token.content, preludeKey)
        const fileName = leanFileName(tokens, idx, env)
        const downloadUrl = buildLeanDownloadUrl(token.content, preludeKey)
        const preludeBadge = preludeKey
          ? `<span class="lean-prelude-badge">前提定義（${preludeKey}）自動付与</span>`
          : ''

        return `<div class="lean-code-wrapper">
  <div class="lean-code-toolbar">
    <div class="lean-code-toolbar-left">
      <span class="lean-code-lang">Lean 4</span>
      ${preludeBadge}
    </div>
    <div class="lean-code-toolbar-right">
      <a class="lean-download-btn" href="${downloadUrl}" download="${fileName}" title="Lean 4 Web が使えないときは、手元の Lean 4 で開けます">⬇ ${fileName}</a>
      <a class="lean-play-btn" href="${url}" target="_blank" rel="noopener noreferrer">▶ Lean 4 Web で開く</a>
    </div>
  </div>
  ${rendered}
</div>`
      }
    },
  },
})
