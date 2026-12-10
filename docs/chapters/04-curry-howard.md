# 第4章：Lean における論理の形式化（カリー＝ハワード対応）

第3章では、「命題をデータとして表し、機械的な推論規則で結論を導く」という形式化の考え方を学びました。  
では、Lean 4 では論理をどうやって形式化しているのでしょうか？

答えは驚くほどシンプルです。

> **命題は「型（`Prop`）」であり、その命題の証明は「その型を持つ値（項）」である。**

この「**命題 ＝ 型、証明 ＝ プログラム（値）**」という対応関係を**カリー＝ハワード対応（Curry-Howard correspondence）**と呼びます。

## 4.1 なぜ「型に値があること」が「証明」になるのか？

Lean 4 では、`1 + 1 = 2` や `P ∧ Q` のような命題は、データ型と同じように**「型」**として表現されます。

- ある命題 `P` が証明できるとは、**型 `P` を持つ値 `hp : P` を実際に1つ構成できること**。
  - ※ `hp` は「命題 `P` についての仮定（Hypothesis）」を表す慣習的な変数名です（`h` が Hypothesis、`p` が命題 `P` に対応）。以降も `hq : Q` や `hpq : P → Q` のように名付けていきます。
- ある命題 `P` が正しくない（矛盾する）ならば、**型 `P` を持つ値は存在しない**（どう頑張ってもその型の値を作れない）。

つまり、**「証明が正しいかどうかのチェック」は、Lean の「型チェック」そのもの**になります！

## 4.2 `Type` と `Prop` とは何か？——「型の型」と `def` / `theorem` の使い分け

第2章で出てきた `α : Type` や、これから登場する `P : Prop` という書き方に違和感を覚えるかもしれません。  
TypeScript や Rust などの一般的なプログラミング言語では「値」と「型」は完全に別世界であり、型そのものにさらに型が付くことはありません。

しかし Lean 4 では、**型そのものも1つの式として扱われ、「型にも型（＝型の種類）」が存在します**。これが **`Type`** と **`Prop`** です（型理論では「宇宙 / universe」とも呼びます）。

::: info この節は少し先取りした内容を含みます
ここでは、第4章の後半や第5章以降で登場する `True` や `rfl`、`theorem` などの仕組みを少し先取りしてまとめています。  
いまの段階では、**「Lean には『型の型』があること」**と**「データ用の `Type` と命題用の `Prop` が区別されていること」**の2点がなんとなく分かれば十分です。細かい使い分けは、先に進んで実際にコードを書いてから、気になったタイミングでまたここに戻ってきて確認してください。
:::

### 「値 → 型 → 型の型（型の種類）」の3層構造

| 値（項） | 型 | 型の型（型の種類） | 用途 |
| :--- | :--- | :--- | :--- |
| `42` | `Nat` | **`Type`** | プログラムで計算するデータ |
| `"Hello"` | `String` | **`Type`** | プログラムで計算するデータ |
| `.cons 1 .nil` | `MyList Nat` | **`Type`** | プログラムで計算するデータ |
| `True.intro` | `True` | **`Prop`** | 論理の命題とその証明 |
| `rfl` | `1 + 1 = 2` | **`Prop`** | 論理の命題とその証明 |

- **`Type`**：「データを表す型」の集まり（`Nat : Type`, `String : Type`, `MyList Nat : Type`）。
- **`Prop`**：「命題を表す型」の集まり（`True : Prop`, `False : Prop`, `(1 + 1 = 2) : Prop`）。

実際に `#check` を使って、Lean 4 Web でこの3層構造を確かめてみましょう！

```lean play
-- 1. 値 → 型 → 型の型（Type の世界：データ）
#check 42            -- 42 : Nat
#check Nat           -- Nat : Type
#check String        -- String : Type

-- 2. 値（証明） → 型（命題） → 型の型（Prop の世界：論理）
#check True.intro    -- True.intro : True
#check True          -- True : Prop
#check (1 + 1 = 2)   -- 1 + 1 = 2 : Prop

-- （おまけ）さらに「型の型」自身にも型があります
#check Prop          -- Prop : Type
#check Type          -- Type : Type 1
```

::: tip `True.intro` の `intro` とは？
`intro` は **Introduction（導入）** の略で、`True.intro` は「`True` という命題の証明を作るためのコンストラクタ」です。標準ライブラリでは `inductive True : Prop where | intro : True` のように定義されています（4.3 で詳しく見ます）。データ型のコンストラクタと並べると次のようになります。

| 型 | コンストラクタ |
| :--- | :--- |
| `Nat` | `Nat.zero`, `Nat.succ` |
| `Bool` | `Bool.true`, `Bool.false` |
| `Unit` | `Unit.unit` |
| `True` | `True.intro` |
| `False` | （存在しない） |
:::

### なぜ `Type` と `Prop` の2種類に分かれているのか？

データ型（`Type`）と命題（`Prop`）はどちらも「型」ですが、Lean 4 があえて両者を分けているのには大切な理由があります。

1. **証明の中身は区別しない（Proof Irrelevance）**：データ型 `Nat` では `1` と `2` は別の値として区別されます。一方、命題 `P : Prop` については「証明が存在するかどうか」だけが重要であり、同じ命題に対する2つの証明 `h1 h2 : P` は Lean 上で同一視されます（`h1 h2 : P` は `(h1 : P) (h2 : P)` をまとめた省略記法で、第1章の `def squareSum (a b : Nat)` のように同じ型の変数を並べて宣言する書き方です）。
2. **実行時コードから消去される**：Lean のプログラムをコンパイルして実行するとき、`Prop` に属する証明はすべて消去されます。そのため、どれだけ長い証明を書いてもプログラムの実行速度やメモリには一切影響しません。

### `def` と `theorem` / `example` の使い分け

この **`Type`（データ）** と **`Prop`（命題）** の区別は、コードを書くときのキーワードの使い分けにもそのまま表れます。

| キーワード | 使う場面 | 例 |
| :--- | :--- | :--- |
| **`def`** | **`Type` に属する型**の定数・関数を定義するとき（計算・データ） | `def double (n : Nat) : Nat := n * 2` |
| **`theorem`** | **`Prop` に属する型（命題）**の値（＝証明）に名前を付けて定義するとき | `theorem true_holds : True := True.intro` |
| **`example`** | 名前を付けずに、その場で証明（や型の値）を試し書きしたいとき | `example : True := True.intro` |

```lean play
-- 返り値の型が Nat（Nat : Type）なので def を使う
def answer : Nat := 42
def addOne (n : Nat) : Nat := n + 1

-- 返り値の型が True（True : Prop）なので theorem を使う
theorem true_holds : True := True.intro

-- 名前を付けずに試したいときは example を使う
example : True := True.intro
```

::: tip `def` と `theorem` の細かい補足
- `Prop` に属する命題の証明をうっかり `def` で書くと、Lean 4 は `use theorem instead of def` という親切な警告を出してくれます。
- 逆に、第7〜8章で登場する「型そのものを返す関数（返り値が `Type`）」や「命題そのものを返す関数＝述語（返り値が `Prop`）」は、証明ではなく**型や命題の定義そのもの**なので `def` を使います。  
  まとめると、**「`P : Prop` であるような命題 `P` の証明を書くときが `theorem` / `example`、それ以外の定数・関数・データ定義は `def`」**と覚えておけばバッチリです！
:::

## 4.3 論理記号はすべてデータ型として定義されている

Lean が素晴らしいのは、論理記号（`→`, `∧`, `∨`, `True`, `False`, `¬`）の意味に合わせて、対応する型をうまく定義している点です。1つずつ見ていきましょう。

### 1. 含意 `P → Q`（「`P` ならば `Q`」）＝ 関数型

「`P` ならば `Q` である」とは、**「`P` の証明をもらえれば、そこから `Q` の証明を作り出せる」**ということです。  
これはまさに、型 `P` の値を受け取って型 `Q` の値を返す**関数型 `P → Q`** そのものです！

- **導入（`P → Q` を証明する）**：`fun (hp : P) => ...` という関数を書くこと。
- **除去（モーダス・ポネンス）**：関数 `f : P → Q` に引数 `hp : P` を適用して `f hp : Q` を得ること。

### 2. 連言 `P ∧ Q`（「`P` かつ `Q`」）＝ ペア（直積型）

「`P` かつ `Q`」が成り立つとは、**「`P` の証明」と「`Q` の証明」の両方を持っている**ことです。  
第1章で見たタプル `A × B` とまったく同じ構造で、Lean の標準ライブラリでは次のように定義されています。

```lean
-- Lean 標準ライブラリでの And の定義イメージ
structure And (a b : Prop) : Prop where
  intro ::
  left  : a
  right : b
```

- **導入（`P ∧ Q` を作る）**：`And.intro hp hq`（または短く `⟨hp, hq⟩`）で2つの証明をペアにする。
  - ※ `⟨` `⟩` はキーボードで普通に打つ不等号 `<` `>` とは**別の文字**です。エディタで `\<` `\>` と打って `Space` / `Tab` で変換して入力します（`<hp, hq>` ではエラーになります）。
- **除去（`P ∧ Q` から取り出す）**：`h.left`（または `h.1`）で `P` の証明を、`h.right`（または `h.2`）で `Q` の証明を取り出す。

### 3. 選言 `P ∨ Q`（「`P` または `Q`」）＝ 直和型

「`P` または `Q`」が成り立つとは、**「`P` の証明を持っている」か「`Q` の証明を持っている」かのどちらか一方である**ことです。  
Rust の `Result` や Haskell の `Either` と同じ直和型として、`inductive` で定義されています。

```lean
-- Lean 標準ライブラリでの Or の定義イメージ
inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b
```

- **導入（`P ∨ Q` を作る）**：`P` の証明があれば `Or.inl hp`、`Q` の証明があれば `Or.inr hq` で構築する。
  - ※ `inl` / `inr` は **Injection Left / Injection Right**（イン・レフト／イン・ライト）の略で、直和型の「左側から値を作る」「右側から値を作る」コンストラクタの伝統的な名前です（Injection は数学用語で「単射」。ここでは直和への入射を表します）。
- **除去（`P ∨ Q` を使う）**：`match h with | Or.inl hp => ... | Or.inr hq => ...`（あるいは `Or.elim`）で場合分けする。両方のケースで同じ結論 `R` を導ければ、`P ∨ Q` から `R` が導ける！

### 4. 真 `True`・偽 `False`・否定 `¬P`

- **`True`（常に真な命題）**：引数のないコンストラクタ `True.intro` を1つだけ持つ型（Unit 型 `Unit` に相当）。いつでも `True.intro` という値を作れるので、常に証明可能です。
- **`False`（常に偽な命題＝矛盾）**：**コンストラクタが1つもない空型**です！

```lean
-- Lean 標準ライブラリでの True と False の定義イメージ
inductive True : Prop where
  | intro : True

inductive False : Prop where
  -- コンストラクタが0個！値を作れない！
```

コンストラクタが0個なので、仮定なしに `False` 型の値を作ることは絶対にできません。  
そしてもし仮定として `hf : False` を手に入れたなら、ありえないケースに対してパターンマッチを行うことで、**任意の命題 `P` を導けます**（`False.elim hf`）。論理学で「矛盾からは何でも導ける（爆発律）」と呼ばれる性質です。

- **`¬P`（`P` の否定）**：Lean では **`P → False` の略記**として定義されています！
  - 「`P` でない」とは、「もし `P` の証明があると仮定すると、矛盾（`False` の値）が作れてしまう」という関数型 `P → False` のことです。

### 対応表のまとめ

| 論理（命題） | 型（プログラミング） | 証明の作り方（導入） | 証明の使い方（除去） |
| :--- | :--- | :--- | :--- |
| `P → Q`（ならば） | 関数型 `P → Q` | `fun hp => ...` | 関数適用 `f hp` |
| `P ∧ Q`（かつ） | ペア `And P Q` | `And.intro hp hq` | `h.left` / `h.right` |
| `P ∨ Q`（または） | 直和型 `Or P Q` | `Or.inl hp` / `Or.inr hq` | `match h with ...` / `Or.elim` |
| `True`（真） | Unit 型 `True` | `True.intro` | — |
| `False`（偽・矛盾） | 空型 `False` | **作れない！** | `False.elim hf` |
| `¬P`（でない） | 関数型 `P → False` | `fun hp => ...` | 関数適用 `hnp hp` |

::: tip 論理記号の入力方法
エディタでは `→`（`\to` または `->`）、`∧`（`\and` または `/\`）、`∨`（`\or` または `\/`）、`¬`（`\not` または `Not P`）と入力できます。バックスラッシュ変換が打ちにくい場合は ASCII 記法（`->`, `/\`, `\/`）をそのまま使っても同じです。
:::

## 4.4 実際に Lean 4 Web で型を確かめてみよう

標準ライブラリの `And`, `Or`, `True`, `False`, `Not` の定義と型を `#print` と `#check` で覗いてみましょう。  
コード中の `variable (P Q : Prop)` は「`P`, `Q` は何らかの命題（`Prop`）を表す変数である」という宣言（`variable (hp : P) (hq : Q)` はその証明を表す変数の宣言）で、後ろの `#check` や `example` で共通して使えます。

```lean play
#print And
#print Or
#print True
#print False
#print Not

-- P, Q が何らかの命題（Prop）であるとする
variable (P Q : Prop)

-- 命題はすべて Prop 型を持つことが確認できる
#check True                 -- True : Prop
#check False                -- False : Prop
#check (P ∧ Q) → (Q ∨ P)    -- P ∧ Q → Q ∨ P : Prop

-- True の値（証明）は作れる
#check True.intro           -- True.intro : True

-- 仮定 hp : P と hq : Q があるとき、直積（∧）や直和（∨）の値（証明）を組み立てられる
variable (hp : P) (hq : Q)

-- 直積（P ∧ Q）：And.intro でペアを作り、.left / .right で取り出す
#check And.intro hp hq           -- ⟨hp, hq⟩ : P ∧ Q（And.intro の省略表記）
#check (And.intro hp hq).left    -- ⟨hp, hq⟩.left : P
#check (And.intro hp hq).right   -- ⟨hp, hq⟩.right : Q

-- 直和（P ∨ Q）：Or.inl（左）または Or.inr（右）で組み立てる
-- （片側だけではもう片方の型が決まらないため、期待する型 : P ∨ Q を添えている）
#check (Or.inl hp : P ∨ Q)       -- Or.inl hp : P ∨ Q
#check (Or.inr hq : P ∨ Q)       -- Or.inr hq : P ∨ Q
```

::: info `#print` の出力は細かいところまで読めなくて OK！
`#print` を実行すると `number of parameters: 2` や `@[implicit_reducible]` のような Lean 内部向けの情報も表示されますが、**表示内容がすべて分からなくても問題ありません**。  
「`And` や `Or`、`True`、`False` も特別な魔法ではなく、何らかのデータ（型や関数）として定義されていて、それぞれ型を持っている」ということが分かれば十分です。
:::

## 4.5 第2章の伏線回収：なぜ Lean は無限ループを許さないのか？

第2章で「Lean 4 は無限ループする再帰関数を禁止する」と述べました。ここでようやく、その本当の理由が分かります。

もし一般的なプログラミング言語のように、任意の型 `P` を返す無限ループ関数が書けてしまったらどうなるでしょうか？

```lean
-- もしこれが許されたら…（Lean では停止性エラーで拒否される）
theorem loop : False := loop
```

型チェックだけを見れば、「`loop` は `False` 型を持つ」ので整合しているように見えます。しかしこれが通ってしまうと、**値が存在してはいけないはずの `False` の値が作れてしまい**、そこから `False.elim loop` によって**ありとあらゆる嘘の命題（たとえば `1 = 2`）が証明できてしまいます**（第3章で学んだ**健全性の破綻**！）。

だからこそ Lean 4 は、すべての関数が必ず停止することを厳しく検査しているのです。

---

<script setup>
const ex4_1 = {
  title: '演習 4.1：カリー＝ハワード対応で値を作ってみよう',
  prompt: '仮定 hp : P と hq : Q を使って、直積（P ∧ Q）・直和（P ∨ Q）・それらを組み合わせた (P ∨ Q) ∧ (Q ∧ True) の3つの型を持つ値（証明項）を順に組み立ててください。And・Or・True・False・Not は 4.3〜4.4 で見た Lean 組み込みのものをそのまま使ってよく、自分で定義し直す必要はありません。',
  starterCode: `variable (P Q : Prop) (hp : P) (hq : Q)

-- 1. 直積（かつ）：P ∧ Q の値を作る
example : P ∧ Q :=
  sorry

-- 2. 直和（または）：P ∨ Q の値を作る（Or.inl / Or.inr のどちらでも OK）
example : P ∨ Q :=
  sorry

-- 3. 組み合わせ：(P ∨ Q) ∧ (Q ∧ True) の値を作る
example : (P ∨ Q) ∧ (Q ∧ True) :=
  sorry`,
  hint: '1つ目は And.intro hp hq、2つ目は Or.inl hp（または Or.inr hq）です。3つ目は外側のペアを And.intro で作り、左側に Or.inl hp、右側に And.intro hq True.intro を入れます。',
  solutionCode: `variable (P Q : Prop) (hp : P) (hq : Q)

-- 1. 直積（かつ）：P ∧ Q の値を作る
example : P ∧ Q :=
  And.intro hp hq

-- 2. 直和（または）：P ∨ Q の値を作る
example : P ∨ Q :=
  Or.inl hp

-- 3. 組み合わせ：(P ∨ Q) ∧ (Q ∧ True) の値を作る
example : (P ∨ Q) ∧ (Q ∧ True) :=
  And.intro (Or.inl hp) (And.intro hq True.intro)`,
  solutionNote: '2つ目や3つ目の Or.inl hp は、Or.inr hq に変えても同じ型の正しい値（証明）になります！',
}
</script>

## 章末ハンズオン演習

<ExerciseBox v-bind="ex4_1" />

---

## まとめ

- Lean 4 では **命題 ＝ 型（`Prop`）**、**証明 ＝ その型を持つ値（項）**（カリー＝ハワード対応）。
- `Type` と `Prop` は**「型の型（型の種類）」**であり、データ型は `Type` に、命題は `Prop` に属する。
- `Type` の型の定数・関数は **`def`**、命題（`Prop`）の証明は **`theorem`**（無名で試すときは **`example`**）で定義する。
- `→` は関数型、`∧` はペア、`∨` は直和型、`True` は Unit 型、`False` は空型、`¬P` は `P → False` として定義されている。
- 正しい（証明可能な）命題の型には値が作れ、矛盾する命題の型には値が作れない。
- 停止性チェックは、`False` の値が無限ループで作られて健全性が壊れるのを防ぐためにある。

次の [第5章：命題論理の証明と型推論の有難み](/chapters/05-proof-terms) では、いよいよタクティクを使わずにベタ書きで命題論理の証明項を書き、そこから**型推論の有難み**を体感します！
