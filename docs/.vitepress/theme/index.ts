import DefaultTheme from 'vitepress/theme'
import type { Theme } from 'vitepress'
import InfoviewStep from './components/InfoviewStep.vue'
import ExerciseBox from './components/ExerciseBox.vue'
import './custom.css'

export default {
  extends: DefaultTheme,
  enhanceApp({ app }) {
    app.component('InfoviewStep', InfoviewStep)
    app.component('ExerciseBox', ExerciseBox)
  },
} satisfies Theme
