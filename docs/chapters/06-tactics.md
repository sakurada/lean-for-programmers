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
| ゴール `P → Q → R` の前提 `P` と `Q` を順に仮定に取り出す | `fun hp hq => _` | `intro hp hq`（名前を並べた順に導入） |
| ゴールにぴったりの項 `e` を当てはめる | `e` | `exact e` |
| 関数 `f : P → Q` を使ってゴール `Q` を `P` に還元する | `f _` | `apply f` |
| ゴール `P ∧ Q` を2つのサブゴールに分割する | `And.intro _ _` | `constructor` |
| ゴール `P ∨ Q` の左側／右側を示すことに決める | `Or.inl _` / `Or.inr _` | `left` / `right` |
| 仮定 `h : P ∧ Q` や `h : P ∨ Q` を分解・場合分けする | `match h with ...` | `cases h with ...` |
| 手元の仮定から中間結果の項 `e : A` を自分で作る（前向き推論） | `let h : A := e; _` | `have h : A := e` |

### `constructor` で分かれたサブゴールとバレット `·` {#tactic-bullets}

`constructor` のようにゴールが複数のサブゴールに分かれたときは、行頭に**バレット（bullet）`·`**（エディタで `\.` と打って `Space` / `Tab` で変換）を置いて、サブゴールを1つずつ証明します。

```lean play
-- constructor でゴールが P → P と Q → Q の2つのサブゴールに分かれる
theorem example_bullet (P Q : Prop) :
    (P → P) ∧ (Q → Q) := by
  constructor
  · intro hp    -- 1つ目のサブゴール P → P だけに集中する
    exact hp
  · intro hq    -- 2つ目のサブゴール Q → Q だけに集中する
    exact hq
```

- `constructor` で分かれた各サブゴールはそれ自体が普通のゴールなので、その中でさらに `intro` や `apply` などのタクティクを使えます。
- `·` の後ろには、インデントを揃えて複数行のタクティクを書けます。インデントが続く範囲が、そのサブゴール専用のブロックです。
- 各 `·` のブロックの終わりまでに、対応するサブゴールを解決しなければエラーになります。そのため、どの行がどのサブゴールの証明なのかが明確になります。

## 6.2 第5章の証明をタクティクで書き直してみよう

第5章でベタ書きした分配律 `P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)` を、今度はタクティクで書いてみましょう。  
各行にカーソルを置いたとき、**Infoview のゴール状態**と**裏側で組み立てられている証明項（`?` が残りの穴）**がどう対応して変化するか、下のステップ解説で確認してください！  
途中の `constructor` で分かれた2つのサブゴールは、6.1 で見た[バレット `·`](#tactic-bullets) を使って `· exact hp`、`· exact hq` の順に解いています。

<InfoviewStep v-bind="step6" />

## 6.3 後ろ向き推論（`apply`）と前向き推論（`have`）

タクティクで証明を組み立てるとき、大きく分けて**2つの進め方**があります。三段論法 `(P → Q) → (Q → R) → (P → R)` を題材に、両方を見比べてみましょう。

### 後ろ向き推論（`apply`）の気持ちよさ

1つ目は、**ゴールから逆算して進める「後ろ向き推論（Backward reasoning）」**です。代表格が **`apply`** タクティクです。

**「ゴール `R` を示すには `Q` を示せばよい → `Q` を示すには `P` を示せばよい → `P` は仮定にある！」**とゴール側から辿っていくと、裏側では**外側から関数の皮を被せて、穴をどんどん内側へ押し込む**形で証明項が組み上がります。

<InfoviewStep v-bind="step6_backward" />

### 前向き推論（自分で項をつくる：`have`）

2つ目は、**手元の仮定を組み合わせて自分で新しい項（中間結果）を作り、ゴールに近づけていく「前向き推論（Forward reasoning）」**です。

Lean のタクティクモードでは、プログラミングの `let` と同じ感覚で **`have 名前 : 型 := 式`** と書くことで、自分で作った証明項を新しい仮定としてコンテキストに追加できます。

<InfoviewStep v-bind="step6_forward" />

::: tip 後ろ向き推論と前向き推論はどう使い分ける？
- **後ろ向き推論（`apply`, `constructor`, `left`, `right`）**：ゴールが明確で、「このゴールを作るには何が必要か」を逆算しやすいときに便利です。
- **前向き推論（`have`）**：手元の仮定を組み合わせて意味のある中間事実に名前を付けたいときや、直感的に「まず A から B が言えて、次に B から C が言える」と順を追って書きたいときに読みやすくなります。
- `have hq : Q := by ...` のように、中間事実の証明の中だけタクティクを使うこともできます。実際の証明では、**後ろ向き推論と前向き推論を自由に組み合わせて使います**！
:::

## 6.4 タネ明かし：`#print` で裏側の証明項を覗く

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

::: tip 記号の入力方法（`⟨a, b⟩`）と基本の7タクティク
- サブゴールを区切る中点 `·` の意味と入力方法は、[6.1 のバレットの説明](#tactic-bullets)を参照してください。
- 慣れてくると `intro ⟨hp, hq⟩` や `exact ⟨hp, hq⟩` のように短く書くこともできます（※ `⟨` `⟩` は半角の `<` `>` とは別の文字で、`\<` `\>` で入力します）。
- まずは `intro`, `exact`, `apply`, `constructor`, `left`, `right`, `cases` の7つをしっかり手に馴染ませましょう。
:::

---

<script setup>
const step6 = {
  title: '分配律をタクティクで1ステップずつ証明する',
  fileName: '6_2_steps.lean',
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
      proofTerm: `?goal`,
      note: 'by に入った直後は、証明全体が1つの大きな穴 ?goal になっています。',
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
      proofTerm: `fun h => ?goal`,
      note: 'intro h は裏側で fun h => ?goal という無名関数の外枠を作り、残りの穴 ?goal の型を (P ∧ Q) ∨ (P ∧ R) に進めます。',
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
      proofTerm: `fun h =>
  match h with
  | And.intro hp hqr => ?intro`,
      note: 'cases h は裏側で h に対する match を作り、hp : P と hqr : Q ∨ R を取り出した状態で新しい穴 ?intro を残します。',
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
      proofTerm: `fun h =>
  match h with
  | And.intro hp hqr =>
    match hqr with
    | Or.inl hq => ?inl
    | Or.inr hr => ?inr`,
      note: 'hqr : Q ∨ R を cases で分解すると、match の2分岐に対応して ?inl と ?inr の2つの穴（サブゴール）に分かれます！',
    },
    {
      label: 'left → constructor で穴を分割',
      code: `theorem and_or_distrib_tactic (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h
  cases h with
  | intro hp hqr =>
    cases hqr with
    | inl hq =>
      left
      constructor`,
      highlightLines: [8, 9],
      tacticState: `case inl.left
P Q R : Prop, hp : P, hq : Q
⊢ P

case inl.right
P Q R : Prop, hp : P, hq : Q
⊢ Q

case inr
P Q R : Prop, hp : P, hr : R
⊢ (P ∧ Q) ∨ (P ∧ R)`,
      proofTerm: `fun h =>
  match h with
  | And.intro hp hqr =>
    match hqr with
    | Or.inl hq => Or.inl (And.intro ?left ?right)
    | Or.inr hr => ?inr`,
      note: 'left が Or.inl (...) を、constructor が And.intro ?left ?right を当てはめたため、?inl の穴が ?left (型 P) と ?right (型 Q) の2つに細分化されました！',
    },
    {
      label: 'exact hp / exact hq で左ケースを閉じる',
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
      highlightLines: [10, 11],
      tacticState: `case inr
P Q R : Prop
hp : P
hr : R
⊢ (P ∧ Q) ∨ (P ∧ R)`,
      proofTerm: `fun h =>
  match h with
  | And.intro hp hqr =>
    match hqr with
    | Or.inl hq => Or.inl (And.intro hp hq)
    | Or.inr hr => ?inr`,
      note: '中点 · で各サブゴールに集中して exact hp と exact hq で埋めることで、?left と ?right の穴が消え、残りは ?inr だけになりました！',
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
      proofTerm: `fun h =>
  match h with
  | And.intro hp hqr =>
    match hqr with
    | Or.inl hq => Or.inl (And.intro hp hq)
    | Or.inr hr => Or.inr (And.intro hp hr)`,
      note: 'inr 側も right と exact And.intro hp hr で埋めると穴がすべて消え、第5章でベタ書きしたのと本質的に同じ証明項が完成します！',
    },
  ],
}

const step6_backward = {
  title: '後ろ向き推論（apply）：ゴールから逆算して外側から項を組み立てる',
  fileName: '6_3_steps.lean',
  playgroundCode: `theorem imp_trans_tactic (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  apply hqr
  apply hpq
  exact hp`,
  steps: [
    {
      label: 'intro で前提をすべて取り出す',
      code: `theorem imp_trans_tactic (P Q R : Prop) :
    (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp`,
      highlightLines: [3],
      tacticState: `P Q R : Prop
hpq : P → Q
hqr : Q → R
hp : P
⊢ R`,
      proofTerm: `fun hpq hqr hp => ?g1   -- ?g1 : R`,
      note: 'intro hpq hqr hp は intro hpq / intro hqr / intro hp の3行と同じで、名前を並べた順に前提を3つ取り出します。残りの穴 ?g1 の型（ゴール）は R です。',
    },
    {
      label: 'apply hqr でゴールを Q へ還元',
      code: `theorem imp_trans_tactic (P Q R : Prop) :
    (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  apply hqr`,
      highlightLines: [4],
      tacticState: `P Q R : Prop
hpq : P → Q
hqr : Q → R
hp : P
⊢ Q`,
      proofTerm: `fun hpq hqr hp => hqr ?g2   -- ?g2 : Q`,
      note: 'hqr : Q → R を apply すると、?g1 の位置に hqr ?g2 をはめ込みます！外側から hqr の皮が被さり、新しい穴 ?g2 の型が Q になりました。',
    },
    {
      label: 'apply hpq でゴールを P へ還元',
      code: `theorem imp_trans_tactic (P Q R : Prop) :
    (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  apply hqr
  apply hpq`,
      highlightLines: [5],
      tacticState: `P Q R : Prop
hpq : P → Q
hqr : Q → R
hp : P
⊢ P`,
      proofTerm: `fun hpq hqr hp => hqr (hpq ?g3)   -- ?g3 : P`,
      note: 'hpq : P → Q を apply すると、?g2 の位置に hpq ?g3 が入ります。残りの穴 ?g3 の型は P です！',
    },
    {
      label: 'exact hp で穴を閉じて完了',
      code: `theorem imp_trans_tactic (P Q R : Prop) :
    (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  apply hqr
  apply hpq
  exact hp`,
      highlightLines: [6],
      tacticState: `No goals`,
      proofTerm: `fun hpq hqr hp => hqr (hpq hp)`,
      note: '最後の穴 ?g3 に仮定 hp をはめ込めば、hqr (hpq hp) が完成します！',
    },
  ],
}

const step6_forward = {
  title: '前向き推論（have）：手元の仮定から自分で項を作って積み上げる',
  fileName: '6_3_steps_2.lean',
  playgroundCode: `theorem imp_trans_forward (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  have hq : Q := hpq hp
  have hr : R := hqr hq
  exact hr`,
  steps: [
    {
      label: 'intro で前提を取り出す',
      code: `theorem imp_trans_forward (P Q R : Prop) :
    (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp`,
      highlightLines: [3],
      tacticState: `P Q R : Prop
hpq : P → Q
hqr : Q → R
hp : P
⊢ R`,
      proofTerm: `fun hpq hqr hp => ?g1   -- ?g1 : R`,
      note: 'スタート地点は同じです。今度はゴール R ではなく、手元にある hpq と hp に注目します。',
    },
    {
      label: 'have で Q の項 hq を自分で作る',
      code: `theorem imp_trans_forward (P Q R : Prop) :
    (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  have hq : Q := hpq hp`,
      highlightLines: [4],
      tacticState: `P Q R : Prop
hpq : P → Q
hqr : Q → R
hp : P
hq : Q
⊢ R`,
      proofTerm: `fun hpq hqr hp =>
  let hq : Q := hpq hp
  ?g2   -- ?g2 : R`,
      note: 'hpq hp という項を自分で作って hq : Q と名付けました！ゴール ⊢ R は変わりませんが、Infoview の仮定に hq : Q が増えています。',
    },
    {
      label: 'have で R の項 hr を自分で作る',
      code: `theorem imp_trans_forward (P Q R : Prop) :
    (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  have hq : Q := hpq hp
  have hr : R := hqr hq`,
      highlightLines: [5],
      tacticState: `P Q R : Prop
hpq : P → Q
hqr : Q → R
hp : P
hq : Q
hr : R
⊢ R`,
      proofTerm: `fun hpq hqr hp =>
  let hq : Q := hpq hp
  let hr : R := hqr hq
  ?g3   -- ?g3 : R`,
      note: 'さらに hqr hq で hr : R を作りました！これでゴール ⊢ R に一致する仮定 hr が手元に揃いました。',
    },
    {
      label: 'exact hr で証明完了',
      code: `theorem imp_trans_forward (P Q R : Prop) :
    (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  have hq : Q := hpq hp
  have hr : R := hqr hq
  exact hr`,
      highlightLines: [6],
      tacticState: `No goals`,
      proofTerm: `fun hpq hqr hp =>
  let hq : Q := hpq hp
  let hr : R := hqr hq
  hr`,
      note: 'exact hr で完了！このように、自分で中間結果の項を組み立てて仮定を増やしていくのが前向き推論です（もちろん直接 exact hqr (hpq hp) と書いても OK です）。',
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
  solutionNote: 'intro hpq hnq hp は intro hpq / intro hnq / intro hp と3行に分けて書くのと同じ意味で、ゴール (P → Q) → (Q → False) → (P → False) の前提が書いた順に hpq, hnq, hp という名前で仮定に入ります。¬Q が Q → False の略記だと知っていると、apply hnq でゴール False を Q に変える流れが自然に書けます！',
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
  solutionNote: 'constructor でゴールが ¬P と ¬Q の2つのサブゴールに分かれ、それぞれのバレット · の中で intro から始めて独立に証明しています（¬P は P → False なので、サブゴールの中でも intro hp が使えます）。ベタ書きしようとすると少し頭をひねりますが、タクティクでゴールを眺めながら1行ずつ進めると迷わず解けることを体感できたでしょうか？',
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
- 基本タクティク：`intro`, `exact`, `apply`, `have`, `constructor`, `left`, `right`, `cases`。
- ゴールから逆算する**後ろ向き推論（`apply`）**と、手元の仮定から中間結果の項を作る**前向き推論（`have`）**を組み合わせて証明を進める。
- `#print` で確認できるように、タクティクが最終的に生成しているのは第5章とまったく同じ「証明項」である。

ここまでで命題論理の証明ができるようになりました。  
しかし、まだ第2章で作った **自作の自然数 `MyNat` やリスト `MyList` の性質**（たとえば「任意のリスト `l` について `reverse (reverse l) = l`」）を言い表すことができません。

次の [第7章：依存型プログラミング入門](/chapters/07-dependent-types) では、それを可能にする強力な型の仕組み——**依存型（Dependent Types）**を学びます！
