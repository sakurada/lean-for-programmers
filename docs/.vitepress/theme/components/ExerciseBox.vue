<script setup lang="ts">
import { computed, ref } from 'vue'
import { useData } from 'vitepress'
import { buildLeanWebUrl, buildLeanDownloadUrl } from '../../preludes'

const props = defineProps<{
  title: string
  prompt: string
  starterCode: string
  hint?: string
  solutionCode: string
  solutionNote?: string
  prelude?: string
}>()

const showHint = ref(false)
const showSolution = ref(false)

const starterUrl = computed(() => buildLeanWebUrl(props.starterCode, props.prelude))
const solutionUrl = computed(() => buildLeanWebUrl(props.solutionCode, props.prelude))

// Lean 4 Web が使えないときのための .lean ファイルのダウンロード
// 「演習 2.1：...」なら ex2_1.lean / ex2_1_solution.lean。番号のない題名のときはページ名から作る
const { page } = useData()
const baseName = computed(() => {
  const m = props.title.match(/演習\s*(\d+)\.(\d+)/)
  if (m) return `ex${m[1]}_${m[2]}`
  const ch = page.value.relativePath.match(/(\d{2})-[^/]*\.md$/)
  return ch ? `ch${ch[1]}_exercise` : 'exercise'
})
const starterFile = computed(() => `${baseName.value}.lean`)
const solutionFile = computed(() => `${baseName.value}_solution.lean`)
const starterDownload = computed(() => buildLeanDownloadUrl(props.starterCode, props.prelude))
const solutionDownload = computed(() => buildLeanDownloadUrl(props.solutionCode, props.prelude))
</script>

<template>
  <div class="exercise-box">
    <div class="exercise-header">
      <div class="exercise-title-wrap">
        <span class="exercise-badge">ハンズオン演習</span>
        <strong>{{ title }}</strong>
      </div>
      <div class="exercise-header-actions">
        <a
          class="lean-download-btn"
          :href="starterDownload"
          :download="starterFile"
          title="Lean 4 Web が使えないときは、手元の Lean 4 で開けます"
        >
          ⬇ {{ starterFile }}
        </a>
        <a class="lean-play-btn" :href="starterUrl" target="_blank" rel="noopener noreferrer">
          ▶ Lean 4 Web で解く
        </a>
      </div>
    </div>

    <div class="exercise-body">
      <p class="exercise-prompt">{{ prompt }}</p>

      <p class="exercise-instruction">
        ※ コード内の <code>sorry</code> の箇所を書き換えて、Lean 4 Web 上でエラーや警告が消えることを確認しましょう。
      </p>

      <pre class="exercise-code"><code>{{ starterCode }}</code></pre>

      <div class="exercise-actions">
        <button v-if="hint" type="button" class="toggle-btn" @click="showHint = !showHint">
          {{ showHint ? '💡 ヒントを隠す' : '💡 ヒントを見る' }}
        </button>
        <button type="button" class="toggle-btn" @click="showSolution = !showSolution">
          {{ showSolution ? '✅ 解答例を隠す' : '✅ 解答例を見る' }}
        </button>
      </div>

      <div v-if="hint && showHint" class="exercise-panel hint-panel">
        <div class="panel-title">ヒント</div>
        <p>{{ hint }}</p>
      </div>

      <div v-if="showSolution" class="exercise-panel solution-panel">
        <div class="panel-header">
          <span class="panel-title">解答例</span>
          <div class="exercise-header-actions">
            <a
              class="lean-download-btn"
              :href="solutionDownload"
              :download="solutionFile"
              title="Lean 4 Web が使えないときは、手元の Lean 4 で開けます"
            >
              ⬇ {{ solutionFile }}
            </a>
            <a class="lean-play-btn" :href="solutionUrl" target="_blank" rel="noopener noreferrer">
              ▶ 解答を Lean 4 Web で開く
            </a>
          </div>
        </div>
        <pre class="exercise-code"><code>{{ solutionCode }}</code></pre>
        <p v-if="solutionNote" class="solution-note">{{ solutionNote }}</p>
      </div>
    </div>
  </div>
</template>

<style scoped>
.exercise-box {
  margin: 1.5rem 0;
  border: 1px solid var(--vp-c-brand-1);
  border-radius: 10px;
  overflow: hidden;
  background: var(--vp-c-bg-soft);
}

.exercise-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 0.75rem;
  padding: 0.7rem 1rem;
  background: var(--vp-c-brand-soft);
  border-bottom: 1px solid var(--vp-c-divider);
  flex-wrap: wrap;
}

.exercise-header-actions {
  display: flex;
  align-items: center;
  gap: 0.5rem;
  flex-wrap: wrap;
}

.exercise-title-wrap {
  display: flex;
  align-items: center;
  gap: 0.6rem;
  font-size: 0.95rem;
}

.exercise-badge {
  font-size: 0.72rem;
  font-weight: 700;
  padding: 0.15rem 0.55rem;
  border-radius: 999px;
  background: var(--vp-c-brand-1);
  color: #ffffff;
}

.exercise-body {
  padding: 1rem;
}

.exercise-prompt {
  margin: 0 0 0.5rem 0;
  font-size: 0.95rem;
}

.exercise-instruction {
  margin: 0 0 0.8rem 0;
  padding: 0.45rem 0.75rem;
  border-radius: 6px;
  background: var(--vp-c-bg-alt);
  color: var(--vp-c-text-2);
  font-size: 0.84rem;
}

.exercise-code {
  margin: 0;
  padding: 0.85rem 1rem;
  border-radius: 8px;
  background: var(--vp-c-bg);
  border: 1px solid var(--vp-c-divider);
  overflow-x: auto;
  font-family: var(--vp-font-family-mono);
  font-size: 0.85rem;
  line-height: 1.6;
}

.exercise-actions {
  display: flex;
  gap: 0.6rem;
  margin-top: 0.85rem;
  flex-wrap: wrap;
}

.toggle-btn {
  padding: 0.35rem 0.85rem;
  border-radius: 6px;
  border: 1px solid var(--vp-c-divider);
  background: var(--vp-c-bg);
  color: var(--vp-c-text-1);
  font-size: 0.84rem;
  font-weight: 600;
  cursor: pointer;
}

.toggle-btn:hover {
  border-color: var(--vp-c-brand-1);
  color: var(--vp-c-brand-1);
}

.exercise-panel {
  margin-top: 0.85rem;
  padding: 0.85rem 1rem;
  border-radius: 8px;
  background: var(--vp-c-bg);
  border: 1px solid var(--vp-c-divider);
}

.hint-panel {
  border-left: 4px solid #f59f00;
}

.solution-panel {
  border-left: 4px solid #2b8a3e;
}

.panel-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 0.75rem;
  margin-bottom: 0.65rem;
  flex-wrap: wrap;
}

.panel-title {
  font-size: 0.84rem;
  font-weight: 700;
  margin-bottom: 0.35rem;
}

.panel-header .panel-title {
  margin-bottom: 0;
}

.solution-note {
  margin: 0.7rem 0 0 0;
  font-size: 0.88rem;
  color: var(--vp-c-text-2);
}
</style>
