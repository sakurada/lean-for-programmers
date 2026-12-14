# 第8章：述語論理と等式の形式化

第7章で学んだ**依存型**を論理（`Prop`）の世界に持ち込むと、ついに「任意の自然数について〇〇」「あるリストが存在して〇〇」といった**述語論理**と**等式**をすべて表現できるようになります！

## 8.1 述語とは「値を受け取って命題を返す関数」

これまで命題 `P : Prop` は単独の主張でした。一方、「`n` は 0 である」「リスト `l` は空である」のように、**値 `x` を受け取って命題を返す関数**を**述語（Predicate）**と呼びます。

```lean play:myNat
-- MyNat を受け取って Prop（命題）を返す関数 ＝ 述語！
def IsZero (n : MyNat) : Prop :=
  n = .zero

#check IsZero              -- MyNat → Prop
#check IsZero .zero        -- Prop（中身は MyNat.zero = MyNat.zero）
#check IsZero (.succ .zero) -- Prop（中身は MyNat.succ MyNat.zero = MyNat.zero）
```

上の `IsZero .zero` は、述語 `IsZero : MyNat → Prop` に値 `.zero` を渡した**関数適用**（一般的なプログラミング言語の `IsZero(.zero)`）であり、その結果が `Prop`（命題）になっています。

ここで、命題と述語の違いを `P` の型で整理しておきましょう。

- **`P : Prop`（命題）**：`P` はそれ自体が 1 つの命題、つまり**それ自体について「正しいか・正しくないか」を議論できる対象**を表します（第4〜6章の命題論理ではこちらを使っていました）。
- **`P : α → Prop`（述語）**：`P` は型 `α` を持つ値 `x` を受け取る述語（関数）であり、**引数 `x` を与えて `P x`（一般的な言語の `P(x)`）にして初めて「正しいか・正しくないか」を議論できる命題（`Prop`）になります**（上の `IsZero` と `IsZero .zero` の関係と同じです）。

::: tip 等式 `=` と比較演算子 `==` の違い
[第2章 2.2](/chapters/02-datatypes#leading-dot-notation) では `def isZero (n : MyNat) : Bool := n == .zero` と書きましたが、上の `IsZero` では `n = .zero` と **`=`** を使っています。Lean 4 では `=` と `==` は役割が明確に異なります。

| | `=`（等式） | `==`（比較演算子） |
| :--- | :--- | :--- |
| 結果の型 | `Prop`（命題） | `Bool`（`true` / `false`） |
| 内部的な定義 | `Eq`（8.4 で詳述） | `BEq.beq`（`deriving BEq` 等で定義） |
| 用途 | 「等しい」という**命題を作る**（証明の対象） | 等しいかどうかを**計算する**（`#eval` や `if` で使う） |

- **`==`** はデータ型ごとに自由に定義（演算子オーバーロード）できる普通の関数です。両辺の値が決まれば `true` / `false` を必ず計算できる必要があります（第2章の `MyNat` で使えたのは、`deriving BEq` で自動生成していたためです）。
- **`=`** は型ごとに定義し直すものではなく、すべての型に共通で固定された「等しい」という命題を作る仕組みです。計算で判定する必要がないため、`deriving` は不要であり、関数型同士（`f = g`）のように計算で比較できない型や、等しいか分からない主張にも常に書けて、それを証明の対象にできます。

```lean play
-- = は「等しいという命題（Prop）」を作る（1 = 2 のような偽の命題も型としては作れる）
#check (1 = 1)        -- Prop
#check (1 = 2)        -- Prop

-- == は真偽値（Bool）を計算する
#check (1 == 1)       -- Bool
#eval 1 == 1          -- true
#eval 1 == 2          -- false

-- 真偽がアルゴリズムで判定（決定）できる命題なら、decide で Bool に変換できる
#eval decide (1 = 1)  -- true
#eval decide (1 = 2)  -- false
```
:::

## 8.2 全称量化子 `∀` ＝ 依存関数型（Π型）

述語 `P : α → Prop` に対し、「**型 `α` を持つ任意の値 `x`** について `P x` が成り立つ」という命題を Lean では **`∀ (x : α), P x`** と書きます（`∀` は `\forall` で入力、または ASCII でそのまま `forall (x : α), P x` と書いても同じです）。ここで「任意の〜」と量化されているのは型 `α` 自体ではなく、固定された型 `α` に属する**値 `x`** です。

実は Lean において、`∀ (x : α), P x` は**依存関数型 `(x : α) → P x` の別表記に過ぎません**（中身は 100% 同じものです！）。

- なぜでしょうか？「型 `α` を持つ任意の値 `x` に対して `P x` が成り立つ」ことを証明するとは、**「型 `α` を持つどんな値 `x` を渡されても、それに対応する `P x` の証明を返せる依存関数」**を作ることだからです！
- そのため、ベタ書きなら `fun x => ...`、タクティクなら `→` とまったく同じ **`intro x`** で任意の `x` を受け取れます。
- 逆に、`h : ∀ x, P x` という仮定を持っていれば、具体的な値 `a` に対して普通の関数適用と同じように **`h a`** と書くだけで `P a` の証明が得られます！

```lean play
-- ∀ の証明（ベタ書き）＝ 普通の依存関数！
theorem forall_demo (α : Type) (P Q : α → Prop) :
    (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) :=
  fun hpq hp x => hpq x (hp x)

-- ∀ の証明（タクティク）＝ intro と apply がそのまま使える！
theorem forall_demo_tactic (α : Type) (P Q : α → Prop) :
    (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) := by
  intro hpq hp x
  apply hpq x
  exact hp x
```

第5〜6章でやった `→` の証明と**ほぼ一字一句同じ**だということに感動しませんか？  
`P → Q` は実は「引数を使わない特殊な依存関数型 `∀ (_ : P), Q`」に過ぎなかったのです。

::: tip 「任意の値 `x`」と「任意の型 `α`」の違い
Lean では型そのものも関数の引数として扱えるため、**値**を量化する場合と**型**を量化する場合を同じ `∀` で書き分けます。

| 記法 | 量化の対象 | 意味 |
| :--- | :--- | :--- |
| `∀ (x : α), P x` | 値 `x` | 型 `α` を固定し、その型を持つすべての**値 `x`** について `P x` が成り立つ |
| `∀ (α : Type), ...` | 型 `α` | `Type` に属するすべての**型 `α`** について成り立つ |

上の `forall_demo (α : Type) ...` のように引数で受け取った `α` も、定理の型の中に `∀ (α : Type), ...` として書くことができます。

```lean play
-- 任意の自然数 x : Nat について x = x（値 x を量化）
theorem self_eq_nat : ∀ (x : Nat), x = x :=
  fun _ => rfl

-- 任意の型 α : Type と、その型を持つ任意の値 x : α について x = x（型と値の両方を量化）
theorem self_eq_any : ∀ (α : Type), ∀ (x : α), x = x :=
  fun _ _ => rfl
```
:::

## 8.3 存在量化子 `∃` ＝ 依存ペア（`Exists`）

「**型 `α` を持つある値 `x`** が存在して `P x` を満たす」という命題は **`∃ (x : α), P x`** と書きます（`∃` は `\exists` で入力、またはそのまま `exists (x : α), P x` と書いても同じです）。

この命題が正しいことを示すには、条件を満たす**型 `α` を持つ具体的な値 `x`** と、その値 `x` について **`P x` が成り立つことの証明**の両方を用意する必要があります。つまり、**「具体的な `α` 型の値 `x`」と「その `x` に対する `P x` の証明」のペア**を作ることにほかなりません。  
2つ目の要素の型 `P x` が1つ目の要素の値 `x` に依存しているので、これはまさに第7章の**依存ペア `(x : α) × B x` の `Prop` 版（`Exists`）**です！

```lean
-- Lean 標準ライブラリでの Exists の定義イメージ（分かりやすさのため {α : Type} として簡略化）
-- コンストラクタ intro に、具体的な値 w : α とその証明 h : p w の（依存）ペアを渡すと、
-- Exists p 型の値（＝「∃ x, p x」の証明）が作れる
inductive Exists {α : Type} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p
```

- **証明の作り方（導入）**：型 `α` を持つ具体的な証拠（witness）`w` と、その `w` が `P w` を満たす証明 `hw : P w` のペア **`⟨w, hw⟩`**（`\<` `\>` で入力。通常の `< >` とは別文字。`Exists.intro w hw` でも同じ）を作る。タクティクでは **`exists w`** と書くと、ゴールが `P w` に変わります！
- **証明の使い方（除去）**：`And` とまったく同じように **`cases h with | intro w hw => ...`** で証拠 `w` とその性質 `hw : P w` を取り出します。

```lean play:myNat
-- 「ある n : MyNat が存在して n = .zero」を証明する（ベタ書き）
-- rfl は x = x という形の恒等式の証明（反射律、次節で解説）。
-- 証拠 .zero と .zero = .zero の証明 rfl のペアを作る（⟨.zero, rfl⟩ でも同じ）
theorem exists_zero : ∃ (n : MyNat), n = .zero :=
  Exists.intro .zero rfl

-- 同じ証明をタクティクで書く
theorem exists_zero_tactic : ∃ (n : MyNat), n = .zero := by
  exists .zero
  -- 残ったゴール .zero = .zero は rfl が自動適用されて閉じる

-- 存在量化子の仮定を分解して使う例（ベタ書き）
theorem exists_and_left_demo (α : Type) (P Q : α → Prop) :
    (∃ x, P x ∧ Q x) → (∃ x, P x) :=
  fun h =>
    match h with
    | Exists.intro w hw => Exists.intro w hw.left

-- 同じ証明をタクティクで書く
theorem exists_and_left_demo_tactic (α : Type) (P Q : α → Prop) :
    (∃ x, P x ∧ Q x) → (∃ x, P x) := by
  intro h
  cases h with
  | intro w hw =>
    exists w
    exact hw.left
```

::: tip `exists` は残ったゴールが自明なら自動で閉じてくれる
`exists w` は本来ゴールを `P w` に変えるタクティクですが、残ったゴールが `.zero = .zero` のように `rfl`（次節）でそのまま示せる等式や、すでに手元にある仮定と一致する場合は、Lean 4 が自動で `rfl` や `exact` を適用して証明を閉じてくれます。

- `exists_zero_tactic` では `exists .zero` の1行だけでゴールが消えるため、次の行に `rfl` を足すと逆に `No goals to be solved` エラーになります。
- 一方 `exists_and_left_demo_tactic` では、残ったゴール `P w` が仮定 `hw : P w ∧ Q w` の一部（`hw.left`）なので自動では閉じず、`exact hw.left` を書いて完了させています。
:::

### カリー＝ハワード対応の完成版

| 命題論理 | 述語論理（依存版） | 型の対応 | タクティク（導入 / 除去） |
| :--- | :--- | :--- | :--- |
| `P → Q` | **`∀ x, P x`** | 関数型 → **依存関数型（Π型）** | `intro x` / `h a`（関数適用） |
| `P ∧ Q` | **`∃ x, P x`** | ペア型 → **依存ペア（`Exists`）** | `exists w`（`⟨w, hw⟩`） / `cases h` |

::: tip 実際の標準ライブラリでは `{α : Sort u}` と定義されている {#sort-u}
本節の `Exists` の定義イメージでは分かりやすさのため `{α : Type}` と書きましたが、実際の Lean 4 標準ライブラリでは **`Sort u`** が使われています。次節 8.4 の等式 `Eq` も同様です。

```lean
-- 実際の標準ライブラリでの定義イメージ（Exists と Eq）
inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p

inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a
```

[第4章 4.2](/chapters/04-curry-howard) で見た `Prop`・`Type`・`Type 1` という「型の型（宇宙 / Universe）」の階層は、内部的には **`Sort`** と**宇宙レベル（Universe Level）**で統一的に表されます。

| 記法 | 意味 |
| :--- | :--- |
| `Sort 0` | `Prop` |
| `Sort 1` | `Type`（`Type 0`） |
| `Sort 2` | `Type 1` |
| `Sort 3` | `Type 2` |
| `Sort u` | 任意の宇宙レベル |

- **`u` は宇宙レベルを表す変数**です（`universe u` と明示的に宣言することもできますが、上のような定義では自動的に束縛されます）。宇宙の階層は `Sort u : Sort (u + 1)` となっているため、第4章で見た `Prop : Type`（`Sort 0 : Sort 1`）や `Type : Type 1`（`Sort 1 : Sort 2`）が成り立ちます。
- `{α : Type}` に限定せず **`{α : Sort u}`** を使うことで、`Prop` や `Type 1` も含めた**任意の宇宙レベルに属する型**を 1 つの定義でまとめて扱えます。これにより、通常のデータだけでなく、たとえば次のような「証明や型そのものについて語る」定理にも同じ `∃` や `=` を使えます。
  - `u = 0`（`α : Prop`）：同じ命題の 2 つの証明 `h1 h2 : P` が等しい（`h1 = h2`）といった、**証明そのものの性質**を述べる
  - `u = 2` 以上（`α : Type 1` など）：「ある型 `α : Type` が存在して…」や型同士の等式 `A = B` のように、**型や構造そのものについての命題**を述べる
- 本教材で扱う通常のデータ型については、`{α : Type}` と考えて差し支えありません。
:::

## 8.4 等式 `=`（`Eq`）と `rfl`・`rw`

プログラムの性質（たとえば `MyNat.add .zero n = n` や `MyList.reverse (MyList.reverse l) = l`）を証明するには、**等式 `a = b`** の扱い方を知る必要があります。

Lean 4 では、等式 `Eq` も特別な組み込みではなく、次の**帰納的命題**として定義されています。

```lean
-- Lean 標準ライブラリでの Eq の定義イメージ（分かりやすさのため {α : Type} として簡略化）
inductive Eq {α : Type} (a : α) : α → Prop where
  | refl : Eq a a
```

コンストラクタは **`Eq.refl`**（反射律：「どんなものも自分自身と等しい」）の1つだけです！（※ 実際の標準ライブラリでは、8.3 の [`Sort u` の補足](#sort-u) と同じく `{α : Sort u}` で定義されています。）

### 1. `rfl`（定義の展開だけで等しいことを示す）

Lean の型チェッカーは、関数の定義を展開して計算（簡約）した結果、左辺と右辺が完全に一致するなら「同じものだ」とみなします（これを**定義的等価 / definitional equality**と呼びます）。  
定義的に等しい等式は、タクティク **`rfl`**（証明項なら `Eq.refl _`）の一撃で証明できます！

```lean play:myNat
-- 具体的な値の計算は定義の展開だけで一致するので rfl！
theorem one_plus_one :
    MyNat.add (.succ .zero) (.succ .zero) = .succ (.succ .zero) := by
  rfl

-- 変数 n が入っていても、第1引数が .zero なら定義の第1節で n に簡約されるので rfl！
theorem add_zero_left (n : MyNat) : MyNat.add .zero n = n := by
  rfl
```

### 2. `rw`（等式による書き換え：rewrite）

仮定や既存の定理 `h : a = b` があるとき、ゴールの中の `a` を `b` に置き換えるタクティクが **`rw [h]`** です。  
逆向き（`b` を `a` に置き換えたいとき）は **`rw [← h]`** と書きます（`←` は `\l` で入力、または `<-` でも書けます）。

```lean play
-- 等式の対称律：a = b ならば b = a
theorem eq_symm_demo (α : Type) (a b : α) (h : a = b) : b = a := by
  rw [h]

-- 等式の推移律：a = b かつ b = c ならば a = c
theorem eq_trans_demo (α : Type) (a b c : α) (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1]
  rw [h2]

-- 逆向きの書き換え（←）
theorem eq_rw_rev (α : Type) (f : α → α) (a b : α) (h : a = b) : f b = f a := by
  rw [← h]
```

::: tip `rw` は書き換え後に両辺が一致すると自動で `rfl` も実行してくれる！
上の `eq_symm_demo` で `rw [h]` をすると、ゴール `b = a` の `a` が `b` に書き換わって `b = b` になり、Lean が自動で `rfl` を適用して証明を閉じてくれます。
:::

---

<script setup>
const ex8_1 = {
  title: '演習 8.1：存在量化子と選言の組み合わせ',
  prompt: '(∃ x, P x ∨ Q x) → (∃ x, P x) ∨ (∃ x, Q x) をタクティクで証明してください。',
  starterCode: `theorem exists_or_demo (α : Type) (P Q : α → Prop) :
    (∃ x, P x ∨ Q x) → (∃ x, P x) ∨ (∃ x, Q x) := by
  sorry`,
  hint: 'intro h のあと cases h with | intro w hw => で証拠 w と hw : P w ∨ Q w を取り出し、さらに cases hw で場合分けして left / right と exists w を使います。',
  solutionCode: `theorem exists_or_demo (α : Type) (P Q : α → Prop) :
    (∃ x, P x ∨ Q x) → (∃ x, P x) ∨ (∃ x, Q x) := by
  intro h
  cases h with
  | intro w hw =>
    cases hw with
    | inl hp =>
      left
      exists w
    | inr hq =>
      right
      exists w`,
  solutionNote: 'Lean 4 の exists w は、残ったゴール P w がコンテキストにそのまま存在すると自動的に exact hp まで済ませてくれることがあります（明示的に exact hp を書いても OK です）。',
}

const ex8_2 = {
  title: '演習 8.2：具体的なリストが存在することの証明',
  prompt: '長さが MyNat.succ (.succ .zero)（つまり 2）である MyList Nat が存在することを証明してください。',
  prelude: 'myList',
  starterCode: `theorem exists_list_len_two :
    ∃ (xs : MyList Nat), MyList.length xs = .succ (.succ .zero) := by
  sorry`,
  hint: '要素が2個の具体的なリスト（たとえば .cons 1 (.cons 2 .nil)）を exists で与え、残った等式を rfl で閉じます。',
  solutionCode: `theorem exists_list_len_two :
    ∃ (xs : MyList Nat), MyList.length xs = .succ (.succ .zero) := by
  exists .cons 1 (.cons 2 .nil)`,
  solutionNote: 'exists のあとに rfl を明示して exists .cons 1 (.cons 2 .nil); rfl と書いても動作します。length (.cons 1 (.cons 2 .nil)) が定義の展開だけで .succ (.succ .zero) と一致するためです！',
}

const ex8_3 = {
  title: '演習 8.3：等式の書き換え（rw）',
  prompt: '仮定 h1 : a = b と h2 : f b = c を使って、f a = c を証明してください。',
  starterCode: `theorem rw_practice (α β : Type) (f : α → β) (a b : α) (c : β)
    (h1 : a = b) (h2 : f b = c) : f a = c := by
  sorry`,
  hint: 'rw [h1] でゴール中の a を b に書き換えると、ゴールが f b = c になります。',
  solutionCode: `theorem rw_practice (α β : Type) (f : α → β) (a b : α) (c : β)
    (h1 : a = b) (h2 : f b = c) : f a = c := by
  rw [h1]
  exact h2`,
  solutionNote: 'rw [h1, h2] とカンマでまとめて1行で書くこともできます。',
}
</script>

## 章末ハンズオン演習

<ExerciseBox v-bind="ex8_1" />

<ExerciseBox v-bind="ex8_2" />

<ExerciseBox v-bind="ex8_3" />

---

## まとめ

- **述語**は「値を受け取って `Prop` を返す関数 `α → Prop`」。
- **`∀ x, P x`** は依存関数型（Π型）、**`∃ x, P x`** は依存ペア（`Exists`）。
- **等式 `=`** は `Eq.refl` で定義され、定義の展開で一致するなら **`rfl`**、既存の等式で書き換えるなら **`rw`** を使う。

いよいよ道具はすべて揃いました！  
次の [第9章：自然数の証明と構造的帰納法](/chapters/09-nat-proofs) では、自作の自然数 `MyNat` についての定理を**構造的帰納法**で証明します。
