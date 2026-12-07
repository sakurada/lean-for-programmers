<script setup lang="ts">
import { computed, ref } from 'vue'
import { buildLeanWebUrl, buildLeanDownloadUrl } from '../../preludes'

export interface StepItem {
  label: string
  code: string
  highlightLines?: number[]
  tacticState: string
  proofTerm?: string
  proofTermTitle?: string
  note: string
  stateTitle?: string
}

const props = defineProps<{
  title?: string
  steps: StepItem[]
  playgroundCode?: string
  prelude?: string
  // ダウンロードする .lean ファイルの名前（例：'6_2_steps.lean'）
  fileName?: string
}>()

const currentIndex = ref(0)

const currentStep = computed(() => props.steps[currentIndex.value])
const codeLines = computed(() => currentStep.value.code.split('\n'))

const playCode = computed(() => props.playgroundCode ?? currentStep.value.code)
const playUrl = computed(() => buildLeanWebUrl(playCode.value, props.prelude))

// Lean 4 Web が使えないときのための .lean ファイルのダウンロード（「Lean 4 Web で確認」と同じ内容）
const downloadUrl = computed(() => buildLeanDownloadUrl(playCode.value, props.prelude))
const downloadName = computed(() => props.fileName ?? 'steps.lean')

function isHighlighted(lineIndex: number): boolean {
  const lines = currentStep.value.highlightLines ?? []
  return lines.includes(lineIndex + 1)
}

function prev() {
  if (currentIndex.value > 0) currentIndex.value--
}

function next() {
  if (currentIndex.value < props.steps.length - 1) currentIndex.value++
}
</script>

<template>
  <div class="infoview-box">
    <div class="infoview-header">
      <div class="infoview-title">
        <span class="infoview-badge">Infoview ステップ解説</span>
        <strong v-if="title">{{ title }}</strong>
      </div>
      <div class="infoview-header-actions">
        <a
          class="lean-download-btn"
          :href="downloadUrl"
          :download="downloadName"
          title="Lean 4 Web が使えないときは、手元の Lean 4 で開けます"
        >
          ⬇ {{ downloadName }}
        </a>
        <a class="lean-play-btn" :href="playUrl" target="_blank" rel="noopener noreferrer">
          ▶ Lean 4 Web で確認
        </a>
      </div>
    </div>

    <div class="infoview-tabs" role="tablist">
      <button
        v-for="(step, idx) in steps"
        :key="idx"
        type="button"
        class="infoview-tab"
        :class="{ active: idx === currentIndex }"
        @click="currentIndex = idx"
      >
        {{ idx + 1 }}. {{ step.label }}
      </button>
    </div>

    <div class="infoview-grid">
      <div class="infoview-pane">
        <div class="pane-label">エディタ（Lean 4）</div>
        <pre class="code-view"><code><span
          v-for="(line, i) in codeLines"
          :key="i"
          class="code-line"
          :class="{ highlighted: isHighlighted(i) }"
        ><span class="line-no">{{ i + 1 }}</span><span class="line-text">{{ line || ' ' }}</span></span></code></pre>
      </div>

      <div class="infoview-pane infoview-state-pane">
        <div class="pane-label">
          {{ currentStep.stateTitle || 'Lean Infoview（型推論・ゴール状態）' }}
        </div>
        <pre class="state-view"><code>{{ currentStep.tacticState }}</code></pre>
      </div>
    </div>

    <div v-if="currentStep.proofTerm" class="infoview-proof-term">
      <div class="pane-label proof-term-label">
        {{ currentStep.proofTermTitle || '🧩 裏側で組み立てられている証明項（? が残りの穴）' }}
      </div>
      <pre class="proof-term-view"><code>{{ currentStep.proofTerm }}</code></pre>
    </div>

    <div class="infoview-note">
      <p>{{ currentStep.note }}</p>
    </div>

    <div class="infoview-nav">
      <button type="button" class="nav-btn" :disabled="currentIndex === 0" @click="prev">
        ← 前のステップ
      </button>
      <span class="step-counter">{{ currentIndex + 1 }} / {{ steps.length }}</span>
      <button
        type="button"
        class="nav-btn"
        :disabled="currentIndex === steps.length - 1"
        @click="next"
      >
        次のステップ →
      </button>
    </div>
  </div>
</template>

<style scoped>
.infoview-box {
  margin: 1.5rem 0;
  border: 1px solid var(--vp-c-divider);
  border-radius: 10px;
  overflow: hidden;
  background: var(--vp-c-bg-soft);
}

.infoview-header-actions {
  display: flex;
  align-items: center;
  gap: 0.5rem;
  flex-wrap: wrap;
}

.infoview-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 0.75rem;
  padding: 0.65rem 1rem;
  background: var(--vp-c-bg-alt);
  border-bottom: 1px solid var(--vp-c-divider);
  flex-wrap: wrap;
}

.infoview-title {
  display: flex;
  align-items: center;
  gap: 0.6rem;
  font-size: 0.92rem;
}

.infoview-badge {
  font-size: 0.72rem;
  font-weight: 700;
  padding: 0.15rem 0.5rem;
  border-radius: 999px;
  background: var(--vp-c-brand-soft);
  color: var(--vp-c-brand-1);
}

.infoview-tabs {
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem;
  padding: 0.55rem 0.9rem;
  border-bottom: 1px solid var(--vp-c-divider);
  background: var(--vp-c-bg);
}

.infoview-tab {
  padding: 0.25rem 0.65rem;
  border-radius: 6px;
  border: 1px solid var(--vp-c-divider);
  background: var(--vp-c-bg-soft);
  color: var(--vp-c-text-2);
  font-size: 0.8rem;
  cursor: pointer;
  transition: all 0.15s ease;
}

.infoview-tab.active {
  background: var(--vp-c-brand-1);
  color: #ffffff;
  border-color: var(--vp-c-brand-1);
  font-weight: 600;
}

.infoview-grid {
  display: grid;
  grid-template-columns: 1.15fr 1fr;
  border-bottom: 1px solid var(--vp-c-divider);
}

@media (max-width: 768px) {
  .infoview-grid {
    grid-template-columns: 1fr;
  }
}

.infoview-pane {
  display: flex;
  flex-direction: column;
  min-width: 0;
}

.infoview-state-pane {
  border-left: 1px solid var(--vp-c-divider);
  background: var(--vp-c-bg);
}

@media (max-width: 768px) {
  .infoview-state-pane {
    border-left: none;
    border-top: 1px solid var(--vp-c-divider);
  }
}

.pane-label {
  padding: 0.35rem 0.85rem;
  font-size: 0.75rem;
  font-weight: 700;
  color: var(--vp-c-text-2);
  background: var(--vp-c-bg-alt);
  border-bottom: 1px solid var(--vp-c-divider);
}

.code-view,
.state-view {
  margin: 0;
  padding: 0.75rem 0;
  overflow-x: auto;
  font-family: var(--vp-font-family-mono);
  font-size: 0.84rem;
  line-height: 1.6;
}

.state-view {
  padding: 0.75rem 0.9rem;
  white-space: pre-wrap;
  color: var(--vp-c-text-1);
}

.code-line {
  display: flex;
  padding: 0 0.75rem;
}

.code-line.highlighted {
  background: var(--vp-c-brand-soft);
  border-left: 3px solid var(--vp-c-brand-1);
  padding-left: calc(0.75rem - 3px);
}

.line-no {
  user-select: none;
  width: 2rem;
  flex-shrink: 0;
  color: var(--vp-c-text-3);
  text-align: right;
  padding-right: 0.75rem;
}

.line-text {
  white-space: pre;
}

.infoview-proof-term {
  border-bottom: 1px solid var(--vp-c-divider);
  background: var(--vp-c-bg-soft);
}

.proof-term-label {
  color: var(--vp-c-brand-1);
  background: var(--vp-c-brand-soft);
}

.proof-term-view {
  margin: 0;
  padding: 0.75rem 0.95rem;
  overflow-x: auto;
  font-family: var(--vp-font-family-mono);
  font-size: 0.84rem;
  line-height: 1.6;
  color: var(--vp-c-text-1);
}

.infoview-note {
  padding: 0.75rem 1rem;
  background: var(--vp-c-bg);
  border-bottom: 1px solid var(--vp-c-divider);
  font-size: 0.9rem;
}

.infoview-note p {
  margin: 0;
}

.infoview-nav {
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0.55rem 0.9rem;
  background: var(--vp-c-bg-alt);
}

.nav-btn {
  padding: 0.3rem 0.8rem;
  border-radius: 6px;
  border: 1px solid var(--vp-c-divider);
  background: var(--vp-c-bg);
  color: var(--vp-c-text-1);
  font-size: 0.82rem;
  font-weight: 600;
  cursor: pointer;
}

.nav-btn:disabled {
  opacity: 0.45;
  cursor: not-allowed;
}

.step-counter {
  font-size: 0.82rem;
  color: var(--vp-c-text-2);
  font-weight: 600;
}
</style>
