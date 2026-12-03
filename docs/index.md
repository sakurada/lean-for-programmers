---
layout: home

hero:
  name: "プログラマのためのLean 4入門"
  text: "型のあるプログラミングから定理証明へ"
  tagline: "環境構築なし・Lean 4 Web で手を動かしながら、カリー＝ハワード対応、型推論、タクティク、依存型、プログラムの正しさの証明までを一気通貫で学ぶハンズオン教材"
  actions:
    - theme: brand
      text: はじめに（進め方）
      link: /setup
    - theme: alt
      text: 第1章から読む
      link: /chapters/01-basics

features:
  - icon: 💻
    title: ブラウザ完結のハンズオン
    details: すべてのコード例・演習問題に「▶ Lean 4 Web で開く」ボタンを用意。インストール不要で、ワンクリックでコードを実行・改造しながら学べます。
  - icon: 🧱
    title: 自作データ型で一貫して学ぶ
    details: 前半で自作した自然数（MyNat）とリスト（MyList）を、そのまま後半の証明編の題材に使います。標準ライブラリの魔法に頼らず本質が見えます。
  - icon: 🔍
    title: 型推論と Infoview の可視化
    details: 「証明項の穴に型推論がゴールを教えてくれる有難み」からタクティクの動作まで、ステップ切替式の Infoview 解説で直感的に理解できます。
  - icon: ✅
    title: rev (rev l) = l の証明まで完走
    details: 関数定義から始まり、命題論理・依存型・構造的帰納法を経て、自作リスト操作プログラムの性質を機械的に証明するところまで到達します。
---

## 対象読者と前提知識

- プログラミング経験があり、再帰を使ったリスト操作を書ける方
- 強い静的型付け言語（TypeScript, Rust, Haskell, Scala, OCaml, Java など）に触れたことがある方
- **論理学や定理証明の事前知識は不要**です

## 学習ロードマップ

| 部 | 章 | テーマ |
| :--- | :--- | :--- |
| **第1部：Lean 4 プログラミング** | [第1章](/chapters/01-basics) | Lean 4 の基本と型システム |
| | [第2章](/chapters/02-datatypes) | 代数的データ型と再帰プログラミング（自作 `MyNat` / `MyList`） |
| **第2部：論理の形式化と命題論理** | [第3章](/chapters/03-formalization) | 論理的な議論の形式化とは何か（健全性・意味論的完全性） |
| | [第4章](/chapters/04-curry-howard) | Lean における論理の形式化（カリー＝ハワード対応） |
| | [第5章](/chapters/05-proof-terms) | 命題論理の証明（ベタ書きと型推論の有難み） |
| | [第6章](/chapters/06-tactics) | タクティクによる対話的証明 |
| **第3部：依存型とプログラム検証** | [第7章](/chapters/07-dependent-types) | 依存型プログラミング入門 |
| | [第8章](/chapters/08-predicate-logic) | 述語論理と等式の形式化 |
| | [第9章](/chapters/09-nat-proofs) | 自然数の証明と構造的帰納法 |
| | [第10章](/chapters/10-list-proofs) | リスト操作プログラムの性質の証明（`rev (rev l) = l`） |

::: info この教材の制作について
この教材（本文・コード例・演習問題・Web サイト）は、作成の方針と進行（[DESIGN.md](https://github.com/sakurada/lean-for-programmers/blob/main/DESIGN.md)）をもとに **AI によって生成**されたものです。なお、教材内の Lean 4 コード例および演習解答は、すべて実際の Lean 4 コンパイラで動作検証を行っています。
:::
