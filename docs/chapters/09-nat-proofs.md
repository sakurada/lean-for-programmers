# 第9章：自然数の証明と構造的帰納法

いよいよ、第2章で自作した自然数 `MyNat` と加算 `MyNat.add` について、数学的な性質を証明していきます！

```lean
-- 第2章で定義した MyNat と MyNat.add の復習
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

def MyNat.add : MyNat → MyNat → MyNat
  | .zero, m   => m
  | .succ n, m => .succ (MyNat.add n m)
```

## 9.1 なぜ `0 + n = n` は `rfl` で通るのに、`n + 0 = n` は通らないのか？

第8章で、`MyNat.add .zero n = n` は `rfl` 一発で証明できることを見ました。  
では、左右をひっくり返した `MyNat.add n .zero = n` も `rfl` で証明できるでしょうか？試してみましょう！

```lean play:myNat
-- これは rfl で通る！
theorem add_zero_left (n : MyNat) : MyNat.add .zero n = n := by
  rfl

-- こちらは rfl だとエラーになる！（コメントを外して試してみよう）
-- theorem add_zero_right (n : MyNat) : MyNat.add n .zero = n := by
--   rfl
```

なぜ `add_zero_right` は `rfl` で通らないのでしょうか？

答えは **`MyNat.add` の定義** にあります。  
`MyNat.add` は**第1引数**でパターンマッチして定義されています。

- `MyNat.add .zero n` → 第1引数が具体的な `.zero` なので、即座に第1節が適用されて `n` に簡約される → 両辺が `n = n` で一致するので `rfl` が通る！
- `MyNat.add n .zero` → 第1引数が未知の変数 `n` のままなので、`.zero` なのか `.succ k` なのか分からず、**定義を展開（簡約）できない**！

このように、`n` が具体的に `.zero` なのか `.succ k` なのか分からないままでは、定義の展開だけで証明を終えることができません。  
すべての自然数 `n : MyNat` について `MyNat.add n .zero = n` を証明するには、**帰納法（構成に関する帰納法／構造的帰納法）**と呼ばれる方法が必要になります。

## 9.2 構成に関する帰納法（構造的帰納法）とは？

`MyNat` の値は、コンストラクタ `.zero` と `.succ` の2つだけで作られています（`.zero`, `.succ .zero`, `.succ (.succ .zero)`, ...）。  
このようにデータの構成方法に沿って、`MyNat` 型を持つ任意の値 `n` についてある性質 `P n` が成り立つことを示す方法が**構成に関する帰納法（構造的帰納法）**です。具体的には、次の2つを示します。

1. **基底ケース（`.zero` の場合）**：`0` について成り立つこと（`P .zero`）
2. **帰納ステップ（`.succ k` の場合）**：ある自然数 `k` について `P k` が成り立つと**仮定（帰納法の仮定）**したとき、その次の数 `.succ k` についても `P (.succ k)` が成り立つこと

なぜこの2つだけで「すべての自然数 `n`」について証明したことになるのでしょうか？

たとえば具体的な値として `n = 2`（`.succ (.succ .zero)`）を与えられたとします。まず基底ケースから `0` についての証明が得られ、そこに帰納ステップを1回適用すると `1` の証明、さらにもう1回適用すると `2` の証明が得られます。  
つまり、**この2つさえ示しておけば、どんな具体的な `n` を与えられても、その `n` についての証明を必ず組み立てられる**のです。

ここで大切なのは、**どんな自然数 `n` であっても「1つ手前（`k`）」をたどっていけば、必ず有限回で `0`（`.zero`）にたどり着く**という点です。`MyNat` は `.zero` から始めて `.succ` を有限回重ねて構成される型だからこそ、どんな `n` も必ず基底ケースまで降りていけます（もし `0` にたどり着かない値が存在したら、この論法は破綻してしまいます）。

今回の `MyNat.add n .zero = n` に当てはめると、必要な2つは次のようになります。

- **基底ケース**：`MyNat.add .zero .zero = .zero`（第1引数が `.zero` なので定義からそのまま成り立つ）
- **帰納ステップ**：「`MyNat.add k .zero = k` が成り立つ」と仮定して、`MyNat.add (.succ k) .zero = .succ k` を示す。左辺は定義より `.succ (MyNat.add k .zero)` になり、仮定で書き換えると `.succ k` に一致する！

そして Lean では、`inductive` による**帰納的定義**を行うことで「どんな値も必ず有限回で基底にたどり着く」ことが型システムの上で保証されており、帰納法で証明を書くときも「基底ケース」と「1つ手前を仮定する帰納ステップ」が漏れなく揃っているかを Lean が自動でチェックしてくれます。  
また、データの構成に沿う考え方なので、自然数だけでなく第10章のリスト `MyList` などの帰納的データ型にもそのまま使えます。

## 9.3 Lean の構造的帰納法 ＝ 証明を返す再帰関数

では、この「構成に関する帰納法」は Lean の世界ではどのように表現されているのでしょうか？

実はカリー＝ハワード対応のもとでは、構造的帰納法は何か特別な魔法の規則ではなく、**単に「自然数 `n` を受け取って `n` についての証明を返す再帰関数」にすぎません**！  
先ほどの「具体的な `n` を与えられたら、1つ手前をたどって証明を組み立てる」という仕組みそのものを、第2章と同じ普通の再帰関数として書いてみましょう。

```lean play:myNat
-- 構造的帰納法は、カリー＝ハワード対応のもとでは「証明を返す再帰関数」そのもの！
theorem MyNat.add_zero_rec : (n : MyNat) → MyNat.add n .zero = n
  | .zero   => rfl
  | .succ k => congrArg MyNat.succ (MyNat.add_zero_rec k)
```

通常の自然数の記号（`0`, `k + 1`, `+`）に置き換えて読むと、この再帰関数がやっていることは次のとおりです。

- **`n` が `0`（`.zero`）のとき**：`0 + 0 = 0` の証明を `rfl`（反射律）で作って返します（基底ケース）。
- **`n` が `k + 1`（`.succ k`）のとき**：まず `MyNat.add_zero_rec k` と再帰呼び出しして 1 つ小さい `k + 0 = k` の証明を作ります（帰納法の仮定）。次に、その等式の両辺に `+ 1`（`MyNat.succ`）を適用する `congrArg MyNat.succ (...)`（`congrArg` については後述）によって、`(k + 0) + 1 = k + 1` の証明を作ります。
- ここで、`MyNat.add` の定義（第2章）により `(k + 1) + 0` は定義を展開するだけで `(k + 0) + 1` と同じになる（定義的等価）ため、`(k + 0) + 1 = k + 1` の証明がそのまま目標である `(k + 1) + 0 = k + 1` の証明として通ります。

**「帰納的データ型に対する再帰関数」と「帰納的データ型に対する構造的帰納法による証明」は、本質的にまったく同じもの**なのです！  
そして `k` が `.succ k` より必ず小さくなり有限回で `.zero` にたどり着くため、第2章で学んだ停止性チェッカーも問題なく通過します（もし無限再帰が許されたら、「0 にたどり着かない」ことと同じになり帰納法も壊れてしまうわけですね）。

::: tip `congrArg` とは？
`congrArg` は **Congruence（合同性）** と **Argument（引数）** に由来する名前で、「等しい 2 つの値に同じ関数を適用した結果も等しい（`a = b` ならば `f a = f b`）」ことを表す Lean 標準ライブラリの定理です。

```lean
-- 標準ライブラリの定理の型（分かりやすさのため Sort を Type に簡略化）
theorem congrArg {α β : Type} {a b : α}
    (f : α → β) (h : a = b) : f a = f b
```

- **第1引数 `f`**：等式の両辺に適用する関数
- **第2引数 `h`**：元の等式 `a = b` の証明
- **返り値**：新しい等式 `f a = f b` の証明

```lean play
-- 簡単な使用例：a = b の両辺に Nat.succ を適用する
example (a b : Nat) (h : a = b) :
    Nat.succ a = Nat.succ b :=
  congrArg Nat.succ h
```

上の `MyNat.add_zero_rec` では、第1引数 `f` に `MyNat.succ`（`+ 1`）、第2引数 `h` に再帰呼び出し `MyNat.add_zero_rec k`（`k + 0 = k` の証明）を渡して、`(k + 0) + 1 = k + 1` の証明を得ています。
:::

### `induction` タクティクで対話的に書く

もちろん、複雑な証明を毎回 `congrArg` などでベタ書きするのは大変です。そこで Lean には、同じ構造的帰納法をタクティクモードで快適に書ける **`induction` タクティク**が用意されています。

下のステップ解説で、`induction n with` を使った `MyNat.add n .zero = n` の証明がどう進むか見てみましょう（`succ k ih` の `ih` が、上の再帰呼び出し `MyNat.add_zero_rec k` にあたります）。

<InfoviewStep v-bind="step9" />

帰納ステップの中では、9.2 で言葉で追った2つの操作をそのままタクティクで実行しています。

- **`dsimp [MyNat.add]`**：指定した関数の**定義を展開して計算（簡約）する**タクティク（definitional simplify の略）。`MyNat.add (.succ k) .zero` を定義に従って `.succ (MyNat.add k .zero)` へ書き換えます。
- **`rw [ih]`**：第8章で学んだ**等式による書き換え**タクティク。帰納法の仮定 `ih : MyNat.add k .zero = k` を使ってゴールの一部を置き換えます（書き換え後に両辺が一致すると自動で `rfl` が適用されて証明が終わります）。

## 9.4 加法の交換律 `add n m = add m n` を証明しよう

次に、`MyNat.add` の交換律 `MyNat.add n m = MyNat.add m n` を証明してみましょう。  
まずは素直に `induction n` で進められるところまで書いてみると、2 つのケースでそれぞれ手が止まります。

```lean play:myNat
-- まずは induction n で進められるところまで書いてみる
theorem MyNat.add_comm_try (n m : MyNat) :
    MyNat.add n m = MyNat.add m n := by
  induction n with
  | zero =>
    dsimp [MyNat.add]
    -- 残りのゴール：m = MyNat.add m .zero
    -- → 9.3 で証明した等式（n + 0 = n）が必要！
    sorry
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]
    -- 残りのゴール：.succ (MyNat.add m k) = MyNat.add m (.succ k)
    -- → 新たに n + (m + 1) = (n + m) + 1 という等式が必要！
    sorry
```

このように、途中で `MyNat.add m .zero = m` と `MyNat.add m (.succ k) = .succ (MyNat.add m k)` という 2 つの等式が必要になることが分かります。そこで、この 2 つの等式をそれぞれ定理として先に証明しておくことにします。

このように、ある定理を証明する際に用いる補助的な定理のことを、数学の言葉では**補題（ほだい、lemma）**と呼ぶ慣習があります。あくまで証明全体での役割による呼び分けなので定理との本質的な違いはなく、Lean 4 でも補題は通常の定理と同じく `theorem` で定義し、`rw` や `apply` で他の証明から再利用します（※ Mathlib を導入した環境では `theorem` の別名として `lemma` と書くこともできます）。  
プログラミングで複雑な処理を小さなヘルパー関数に分割するのと同じように、**必要な部品を小さな補題として先に証明してから、本命の定理を組み立てる**のが定理証明の王道パターンです！

```lean play:myNat
-- 補題1：n + 0 = n
theorem MyNat.add_zero (n : MyNat) : MyNat.add n .zero = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]

-- 補題2：n + (m + 1) = (n + m) + 1
theorem MyNat.add_succ (n m : MyNat) :
    MyNat.add n (.succ m) = .succ (MyNat.add n m) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]

-- 本命：加法の交換律 n + m = m + n
theorem MyNat.add_comm (n m : MyNat) :
    MyNat.add n m = MyNat.add m n := by
  induction n with
  | zero =>
    -- ゴール：MyNat.add .zero m = MyNat.add m .zero
    dsimp [MyNat.add]
    rw [MyNat.add_zero]
  | succ k ih =>
    -- ゴール：MyNat.add (.succ k) m = MyNat.add m (.succ k)
    dsimp [MyNat.add]
    rw [ih]
    rw [MyNat.add_succ]
```

Lean 4 Web で開いて、`MyNat.add_comm` の各行にカーソルを当てながら、ゴールが少しずつ書き換わっていく様子を観察してみてください！

::: tip 定義展開と書き換えを自動化する `simp` タクティク
- `dsimp [MyNat.add]` は**定義の展開（簡約）だけ**、`rw [ih]` は**指定した等式による1回の書き換え**を行うため、証明の途中経過が追いやすく学習に最適です。
- 慣れてくると **`simp [MyNat.add, ih]`** のように書くことで、定義展開と等式による書き換えを**何度も自動で繰り返して**一気に単純化できます。まずは `dsimp` と `rw` で1ステップずつ仕組みを掴みましょう！
:::

---

<script setup>
const step9 = {
  title: 'MyNat.add n .zero = n を構造的帰納法で証明する',
  fileName: '9_3_steps.lean',
  prelude: 'myNat',
  playgroundCode: `theorem MyNat.add_zero (n : MyNat) : MyNat.add n .zero = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]`,
  steps: [
    {
      label: '初期ゴール',
      code: `theorem MyNat.add_zero (n : MyNat) :
    MyNat.add n .zero = n := by
  sorry`,
      highlightLines: [2],
      tacticState: `n : MyNat
⊢ MyNat.add n .zero = n`,
      note: '第1引数が変数 n なので rfl では進めません。n の構造に沿って induction を行います。',
    },
    {
      label: 'induction n で2ケースに分岐',
      code: `theorem MyNat.add_zero (n : MyNat) :
    MyNat.add n .zero = n := by
  induction n with
  | zero =>
  | succ k ih =>`,
      highlightLines: [3, 4, 5],
      tacticState: `case zero
⊢ MyNat.add MyNat.zero MyNat.zero = MyNat.zero

case succ
k : MyNat
ih : MyNat.add k MyNat.zero = k
⊢ MyNat.add (MyNat.succ k) MyNat.zero = MyNat.succ k`,
      note: '基底ケース（zero）と帰納ステップ（succ k）に分かれ、succ ケースには帰納法の仮定 ih : MyNat.add k .zero = k が自動で追加されます！',
    },
    {
      label: 'zero ケースを rfl で閉じる',
      code: `theorem MyNat.add_zero (n : MyNat) :
    MyNat.add n .zero = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>`,
      highlightLines: [5],
      tacticState: `case succ
k : MyNat
ih : MyNat.add k MyNat.zero = k
⊢ MyNat.add (MyNat.succ k) MyNat.zero = MyNat.succ k`,
      note: 'zero ケースは MyNat.add .zero .zero が定義から .zero に簡約されるため rfl で即完了！',
    },
    {
      label: '定義を展開し rw [ih] で書き換える',
      code: `theorem MyNat.add_zero (n : MyNat) :
    MyNat.add n .zero = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]`,
      highlightLines: [7, 8],
      tacticState: `--- dsimp [MyNat.add] 直後 ---
k : MyNat
ih : MyNat.add k MyNat.zero = k
⊢ MyNat.succ (MyNat.add k MyNat.zero) = MyNat.succ k

--- rw [ih] 直後 ---
No goals（証明完了！）`,
      note: 'dsimp [MyNat.add] で MyNat.add (.succ k) .zero の定義を1ステップ展開すると、中に MyNat.add k .zero が現れます！ここを帰納法の仮定 rw [ih] で k に書き換えれば両辺が一致して証明完了です！',
    },
  ],
}

const ex9_1 = {
  title: '演習 9.1：加法の結合律',
  prompt: '任意の a, b, c : MyNat に対して、MyNat.add (MyNat.add a b) c = MyNat.add a (MyNat.add b c) を構造的帰納法で証明してください。',
  prelude: 'myNat',
  starterCode: `theorem MyNat.add_assoc (a b c : MyNat) :
    MyNat.add (MyNat.add a b) c = MyNat.add a (MyNat.add b c) := by
  sorry`,
  hint: 'MyNat.add は第1引数で再帰しているので、一番左の変数 a について induction a with | zero => ... | succ k ih => ... を行うと綺麗に簡約されます。',
  solutionCode: `theorem MyNat.add_assoc (a b c : MyNat) :
    MyNat.add (MyNat.add a b) c = MyNat.add a (MyNat.add b c) := by
  induction a with
  | zero =>
    rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]`,
  solutionNote: 'どの変数について帰納法を回すかがポイントです。関数の定義がパターンマッチしている引数（今回は第1引数 a）に合わせると、定義の展開がスムーズに進みます！',
}

const ex9_2 = {
  title: '演習 9.2：2倍関数と加算の一致',
  prompt: '第2章の演習で作った MyNat.double について、任意の n : MyNat に対して MyNat.double n = MyNat.add n n であることを証明してください。',
  prelude: 'myNat',
  starterCode: `def MyNat.double : MyNat → MyNat
  | .zero   => .zero
  | .succ n => .succ (.succ (MyNat.double n))

theorem MyNat.add_succ (n m : MyNat) :
    MyNat.add n (.succ m) = .succ (MyNat.add n m) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]

theorem MyNat.double_eq_add (n : MyNat) :
    MyNat.double n = MyNat.add n n := by
  sorry`,
  hint: 'induction n で進めます。succ k ケースで dsimp [MyNat.double, MyNat.add] をすると右辺に MyNat.add k (.succ k) が現れるので、補題 MyNat.add_succ を使って外に .succ を出しましょう！',
  solutionCode: `def MyNat.double : MyNat → MyNat
  | .zero   => .zero
  | .succ n => .succ (.succ (MyNat.double n))

theorem MyNat.add_succ (n m : MyNat) :
    MyNat.add n (.succ m) = .succ (MyNat.add n m) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [MyNat.add]
    rw [ih]

theorem MyNat.double_eq_add (n : MyNat) :
    MyNat.double n = MyNat.add n n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    dsimp [MyNat.double, MyNat.add]
    rw [MyNat.add_succ]
    rw [ih]`,
  solutionNote: '2つの異なる実装（double と fun n => add n n）がすべての入力で同じ結果を返すことを証明できました！これこそプログラムの等価性検証の基本です。',
}
</script>

## 章末ハンズオン演習

<ExerciseBox v-bind="ex9_1" />

<ExerciseBox v-bind="ex9_2" />

---

## まとめ

- 関数の定義が第1引数でパターンマッチしている場合、変数が第1引数にある等式は `rfl` では簡約できず、**構造的帰納法（`induction`）**が必要になる。
- 構造的帰納法は、カリー＝ハワード対応のもとでは**再帰関数**と同じ構造を持つ。
- 複雑な性質は、まず小さな**補題**に分解してから `rw` で組み合わせる。

いよいよ最終章です！  
次の [第10章：リスト操作プログラムの性質の証明](/chapters/10-list-proofs) では、自作リスト `MyList` について **`MyList.reverse (MyList.reverse xs) = xs`** を証明してゴールテープを切りましょう！
