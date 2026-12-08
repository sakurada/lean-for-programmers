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

## 9.2 構造的帰納法（`induction`）＝ 再帰関数の証明版！

未知の `n : MyNat` について性質を証明するには、`MyNat` の構成方法（`.zero` か `.succ k` か）に沿って場合分けし、`.succ k` のケースでは「ひと回り小さい `k` について成り立つ」という**帰納法の仮定（`ih`）**を使います。

これが**構造的帰納法（`induction` タクティク）**です！

下のステップ解説で、`MyNat.add n .zero = n` の証明がどう進むか見てみましょう。

<InfoviewStep v-bind="step9" />

### アハ体験：帰納法 ＝ 証明を返す再帰関数！

実は、`induction` を使わずに**第2章と同じ普通の再帰関数**として `add_zero` の証明項を書くこともできます！

```lean play:myNat
-- 構造的帰納法は、カリー＝ハワード対応のもとでは「再帰関数」そのもの！
theorem MyNat.add_zero_rec : (n : MyNat) → MyNat.add n .zero = n
  | .zero   => rfl
  | .succ k => congrArg MyNat.succ (MyNat.add_zero_rec k)
```

- 基底ケース `| .zero => rfl` が再帰のベースケース
- 再帰呼び出し `MyNat.add_zero_rec k` が帰納法の仮定 `ih`（`MyNat.add k .zero = k` の証明）
- `congrArg MyNat.succ` が「`a = b` なら `succ a = succ b`」という等式の適用

**「帰納的データ型に対する再帰関数」と「帰納的データ型に対する構造的帰納法による証明」は、本質的にまったく同じもの**なのです！  
そして `k` が `.succ k` より小さいので、第2章で学んだ停止性チェッカーも問題なく通過します（もし無限再帰が許されたら帰納法も壊れてしまうわけですね）。

## 9.3 加法の交換律 `add n m = add m n` を証明しよう

次に、`MyNat.add` の交換律 `MyNat.add n m = MyNat.add m n` を証明してみましょう。  
実際に `induction n` をしてみると、途中で `MyNat.add m (.succ k) = .succ (MyNat.add m k)` という等式が必要になることが分かります。

このように、**必要な部品を小さな補題（補助定理）として先に証明してから、本命の定理を組み立てる**のが定理証明の王道パターンです（プログラムを小さな関数に分割するのと同じです！）。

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

::: tip `dsimp` と `simp` の違い
- `dsimp [MyNat.add]` は**定義の展開（簡約）だけ**を丁寧に行うタクティクなので、証明の途中経過が追いやすく学習に最適です。
- 慣れてくると `simp [MyNat.add, ih]` のように書くと、定義展開と書き換えをまとめて自動で行ってくれます。まずは `dsimp` と `rw` で1ステップずつ仕組みを掴みましょう！
:::

---

<script setup>
const step9 = {
  title: 'MyNat.add n .zero = n を構造的帰納法で証明する',
  fileName: '9_2_steps.lean',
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
