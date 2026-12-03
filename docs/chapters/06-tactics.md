# 第6章：タクティクによる対話的証明

第5章の最後で、「証明項の途中に穴（`_`）を置き、**型推論に『この穴にはどんな型が必要か』を教えてもらいながら少しずつ埋めていく**」という体験をしました。

Lean の**タクティク（tactic）**とは、まさにこの「穴を空けた証明項を、型推論の結果（ゴールと仮定）を見ながら対話的に少しずつ埋めていく作業」を、専用のコマンド列で快適に書けるようにした仕組みです。

## 6.1 タクティクの正体は「穴を埋めるビルダー」

`by` キーワードの後ろにタクティクを書くと、Lean は**タクティクモード**に入ります。

実はタクティクは特別な魔法のエンジンではありません。内部的には、

1. 最初に「証明全体」を1つの大きな穴（メタ変数 `?m`）として作る。
2. 型推論によって、その穴の型（ゴール `⊢ ...`）と現在の仮定一覧を Infoview に表示する。
3. あなたがタクティクを1行書くたびに、その穴を「具体的な式の一部 ＋ 新しい小さな穴」で置き換える。
4. すべての穴が消えたら（`No goals`）、裏側で完成した**普通の証明項**を型チェッカーに渡して検証する。

という流れで動いています。

### ベタ書きの証明項と基本タクティクの対応

| やりたいこと | ベタ書き（穴 `_` 付き） | タクティク |
| :--- | :--- | :--- |
| ゴール `P → Q` の前提 `P` を仮定に取り出す | `fun h => _` | `intro h` |
| ゴールにぴったりの項 `e` を当てはめる | `e` | `exact e` |
| 関数 `f : P → Q` を使ってゴール `Q` を `P` に還元する | `f _` | `apply f` |
| ゴール `P ∧ Q` を2つのサブゴールに分割する | `And.intro _ _` | `constructor` |
| ゴール `P ∨ Q` の左側／右側を示すことに決める | `Or.inl _` / `Or.inr _` | `left` / `right` |
| 仮定 `h : P ∧ Q` や `h : P ∨ Q` を分解・場合分けする | `match h with ...` | `cases h with ...` |

## 6.2 第5章の証明をタクティクで書き直してみよう

第5章でベタ書きした分配律 `P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)` を、今度はタクティクで書いてみましょう。  
各行にカーソルを置いたとき、Infoview（型推論が提示してくれるゴール）がどう変化するか、下のステップ解説で確認してください！

<InfoviewStep v-bind="step6" />

### 後ろ向き推論（`apply`）の気持ちよさ

タクティクの中でも特に便利なのが **`apply`** です。  
たとえば三段論法 `(P → Q) → (Q → R) → (P → R)` を `apply` で証明してみましょう。

```lean play
theorem imp_trans_tactic (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  -- 今のゴールは ⊢ R。hqr : Q → R があるので、Q を示せばよい！
  apply hqr
  -- ゴールが ⊢ Q に変わった！hpq : P → Q があるので、P を示せばよい！
  apply hpq
  -- ゴールが ⊢ P に変わった！手元に hp : P がある！
  exact hp
```

このように、**「ゴール `R` を示すには `Q` を示せばよい → `Q` を示すには `P` を示せばよい → `P` は仮定にある！」**とゴールから逆算して進められる（後ろ向き推論）のがタクティクの大きな魅力です。

## 6.3 タネ明かし：`#print` で裏側の証明項を覗く

「タクティクは裏側で普通の証明項を組み立てているだけ」ということを、`#print` コマンドで実際に確かめてみましょう！

```lean play
theorem imp_trans_tactic (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  apply hqr
  apply hpq
  exact hp

-- タクティクが生成した実際の証明項を表示する！
#print imp_trans_tactic
```

Lean 4 Web で実行して `#print imp_trans_tactic` の行にカーソルを置くと、次のように表示されます。

```text
theorem imp_trans_tactic : ∀ (P Q R : Prop), (P → Q) → (Q → R) → P → R :=
fun P Q R hpq hqr hp => hqr (hpq hp)
```

なんと、**第5章で手でベタ書きした `fun hpq hqr hp => hqr (hpq hp)` と完全に同じ証明項が生成されています！**

だからこそ、タクティクの途中に `sorry` を書いて一部だけ後回しにしたり、`exact And.intro hp hr` のようにベタ書きの項とタクティクを自由に混ぜて書いたりできるのです。

::: tip 記号の入力方法（`·` や `⟨a, b⟩`）と基本の7タクティク
- サブゴールを区切る中点 **`·`** は、エディタで **`\.`** と打って `Space` / `Tab` で変換します。
- 慣れてくると `intro ⟨hp, hq⟩` や `exact ⟨hp, hq⟩` のように短く書くこともできます（※ `⟨` `⟩` は半角の `<` `>` とは別の文字で、`\<` `\>` で入力します）。
- まずは `intro`, `exact`, `apply`, `constructor`, `left`, `right`, `cases` の7つをしっかり手に馴染ませましょう。
:::

---

<script setup>
const step6 = {
  title: '分配律をタクティクで1ステップずつ証明する',
  playgroundCode: `theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h
  cases h with
  | intro hp hqr =>
    cases hqr with
    | inl hq =>
      left
      constructor
      · exact hp
      · exact hq
    | inr hr =>
      right
      exact And.intro hp hr`,
  steps: [
    {
      label: 'by に入った直後',
      code: `theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  sorry`,
      highlightLines: [2],
      tacticState: `P Q R : Prop
⊢ P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)`,
      note: 'by に入った直後は、命題全体が1つのゴール（穴）になっています。',
    },
    {
      label: 'intro h で仮定を取り出す',
      code: `theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h`,
      highlightLines: [3],
      tacticState: `P Q R : Prop
h : P ∧ (Q ∨ R)
⊢ (P ∧ Q) ∨ (P ∧ R)`,
      note: 'intro h により、矢印の左辺が仮定 h としてコンテキストに入り、残りのゴールが (P ∧ Q) ∨ (P ∧ R) に変わりました。',
    },
    {
      label: 'cases h で And を分解',
      code: `theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h
  cases h with
  | intro hp hqr =>`,
      highlightLines: [4, 5],
      tacticState: `case intro
P Q R : Prop
hp : P
hqr : Q ∨ R
⊢ (P ∧ Q) ∨ (P ∧ R)`,
      note: 'cases h でペアを分解すると、hp : P と hqr : Q ∨ R という2つの仮定に分かれます。',
    },
    {
      label: 'cases hqr で Or を場合分け',
      code: `theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h
  cases h with
  | intro hp hqr =>
    cases hqr with
    | inl hq =>
    | inr hr =>`,
      highlightLines: [6, 7],
      tacticState: `case inl
P Q R : Prop
hp : P
hq : Q
⊢ (P ∧ Q) ∨ (P ∧ R)

case inr
P Q R : Prop
hp : P
hr : R
⊢ (P ∧ Q) ∨ (P ∧ R)`,
      note: 'hqr : Q ∨ R を cases で分解すると、inl と inr の2つのサブゴールに自動で分岐します！',
    },
    {
      label: 'left → constructor で穴を細分化',
      code: `theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h
  cases h with
  | intro hp hqr =>
    cases hqr with
    | inl hq =>
      left
      constructor
      · exact hp
      · exact hq`,
      highlightLines: [8, 9, 10, 11],
      tacticState: `--- constructor 直後のゴール ---
case inl.left
P Q R : Prop, hp : P, hq : Q
⊢ P

case inl.right
P Q R : Prop, hp : P, hq : Q
⊢ Q

（2つとも exact で閉じて解決！）`,
      note: 'left で左側 (P ∧ Q) を選び、constructor で ⊢ P と ⊢ Q の2つに分割。中点 · でそれぞれのゴールに集中して exact hp / exact hq で閉じます。',
    },
    {
      label: '右ケースも閉じて証明完了',
      code: `theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h
  cases h with
  | intro hp hqr =>
    cases hqr with
    | inl hq =>
      left
      constructor
      · exact hp
      · exact hq
    | inr hr =>
      right
      exact And.intro hp hr`,
      highlightLines: [12, 13, 14],
      tacticState: `No goals
（すべての穴が埋まり、証明完了！）`,
      note: 'inr 側も right と exact And.intro hp hr（ベタ書きの項をそのまま渡すこともできる！）で閉じると、No goals となり証明完了です！',
    },
  ],
}

const ex6_1 = {
  title: '演習 6.1：選言の交換律をタクティクで書く',
  prompt: '第5章でベタ書きした P ∨ Q → Q ∨ P を、intro, cases, left, right, exact を使って証明してください。',
  starterCode: `theorem or_comm_tactic (P Q : Prop) : P ∨ Q → Q ∨ P := by
  sorry`,
  hint: 'intro h のあと、cases h with | inl hp => ... | inr hq => ... で場合分けし、それぞれ right / left を使います。',
  solutionCode: `theorem or_comm_tactic (P Q : Prop) : P ∨ Q → Q ∨ P := by
  intro h
  cases h with
  | inl hp =>
    right
    exact hp
  | inr hq =>
    left
    exact hq`,
  solutionNote: 'inl のときは hp : P があるので、ゴール Q ∨ P の右側（right）を選びます。',
}

const ex6_2 = {
  title: '演習 6.2：対偶を apply を使って証明する',
  prompt: '(P → Q) → (¬Q → ¬P) をタクティクで証明してください。（ヒント：¬P は P → False なので、intro hp で P を仮定に取り出せます！）',
  starterCode: `theorem contrapositive_tactic (P Q : Prop) : (P → Q) → (¬Q → ¬P) := by
  sorry`,
  hint: 'intro hpq hnq hp とすると、ゴールが False になります。hnq : Q → False なので apply hnq でゴールが Q に変わり、さらに apply hpq で P に変わります。',
  solutionCode: `theorem contrapositive_tactic (P Q : Prop) : (P → Q) → (¬Q → ¬P) := by
  intro hpq hnq hp
  apply hnq
  apply hpq
  exact hp`,
  solutionNote: '¬Q が Q → False の略記だと知っていると、apply hnq でゴール False を Q に変える流れが自然に書けます！',
}

const ex6_3 = {
  title: '演習 6.3：ド・モルガンの法則（片方向）',
  prompt: '¬(P ∨ Q) → ¬P ∧ ¬Q をタクティクで証明してください。',
  starterCode: `theorem de_morgan_1 (P Q : Prop) : ¬(P ∨ Q) → ¬P ∧ ¬Q := by
  sorry`,
  hint: 'intro h のあと constructor で ¬P と ¬Q に分割します。¬P は P → False なので intro hp のあと apply h でゴールを P ∨ Q に変え、left; exact hp で閉じられます。',
  solutionCode: `theorem de_morgan_1 (P Q : Prop) : ¬(P ∨ Q) → ¬P ∧ ¬Q := by
  intro h
  constructor
  · intro hp
    apply h
    left
    exact hp
  · intro hq
    apply h
    right
    exact hq`,
  solutionNote: 'ベタ書きしようとすると少し頭をひねりますが、タクティクでゴールを眺めながら1行ずつ進めると迷わず解けることを体感できたでしょうか？',
}
</script>

## 章末ハンズオン演習

第5章で扱った命題や少し複雑な命題を、タクティクを使って解いてみましょう。Lean 4 Web の右側（Infoview）で毎行ゴールの変化を眺めながら進めるのがコツです！

<ExerciseBox v-bind="ex6_1" />

<ExerciseBox v-bind="ex6_2" />

<ExerciseBox v-bind="ex6_3" />

---

## まとめ

- タクティク（`by ...`）は、証明項に穴（メタ変数）を残したまま、**型推論が教えてくれるゴールと仮定を見ながら1ステップずつ穴を埋めていく対話的ツール**。
- 基本タクティク：`intro`, `exact`, `apply`, `constructor`, `left`, `right`, `cases`。
- `#print` で確認できるように、タクティクが最終的に生成しているのは第5章とまったく同じ「証明項」である。

ここまでで命題論理の証明ができるようになりました。  
しかし、まだ第2章で作った **自作の自然数 `MyNat` やリスト `MyList` の性質**（たとえば「任意のリスト `l` について `reverse (reverse l) = l`」）を言い表すことができません。

次の [第7章：依存型プログラミング入門](/chapters/07-dependent-types) では、それを可能にする強力な型の仕組み——**依存型（Dependent Types）**を学びます！
