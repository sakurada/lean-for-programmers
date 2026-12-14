# 第10章：リスト操作プログラムの性質の証明

ついに最終章です！  
第2章で自分で実装したリスト型 `MyList` と操作関数（`append`, `reverse`, `length`）を使って、本教材の最終目標である次の定理を証明します。

> **任意の型 `α` の、任意のリスト `xs : MyList α` について、`MyList.reverse (MyList.reverse xs) = xs` が成り立つ。**

テストケースを100個書く代わりに、**無限に存在するすべてのリストに対してバグがないことを型チェッカーで 100% 保証**しましょう！

```lean
-- 第2章で定義した MyList と操作関数の復習
inductive MyList (α : Type) where
  | nil  : MyList α
  | cons : α → MyList α → MyList α

def MyList.append {α : Type} : MyList α → MyList α → MyList α
  | .nil, ys       => ys
  | .cons x xs, ys => .cons x (MyList.append xs ys)

def MyList.reverse {α : Type} : MyList α → MyList α
  | .nil       => .nil
  | .cons x xs => MyList.append (MyList.reverse xs) (.cons x .nil)
```

## 10.1 いきなり証明しようとして「必要な補題」を発見する

まずは素直に `MyList.reverse (MyList.reverse xs) = xs` に対して `induction xs` をかけてみましょう。

```lean play:myList
-- まずは induction xs で進められるところまで書いてみる
theorem MyList.reverse_reverse_try {α : Type} (xs : MyList α) :
    MyList.reverse (MyList.reverse xs) = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]
    -- 残りのゴール：MyList.reverse (MyList.append (MyList.reverse xs) (.cons x .nil)) = .cons x xs
    -- → 外側の reverse (append ...) を分解できず、ここで手が止まる！
    sorry
```

- `nil` ケース：`reverse (reverse nil) = nil` → 定義の展開だけで `nil = nil` なので `rfl` で完了！
- `cons x xs` ケース：帰納法の仮定は `ih : reverse (reverse xs) = xs`。ゴール `reverse (reverse (cons x xs)) = cons x xs` の内側を `dsimp [MyList.reverse]` で展開すると、次の形になります：
  ```text
  reverse (append (reverse xs) (cons x nil)) = cons x xs
  ```

ここで手が止まります。  
外側に **`reverse (append ... ...)`** という形が出てきてしまいました。`reverse` は `append` の中をそのままでは見通せないため、ここで次の補題が必要だと分かります！

> **欲しい補題（`reverse_append`）**：  
> 2つのリストを連結してから逆順にしたものは、それぞれを逆順にしてから**逆の順番で連結したもの**に等しい。
> ```text
> reverse (append xs ys) = append (reverse ys) (reverse xs)
> ```

さらにこの補題を証明しようとすると、`append` の基本性質として次の2つの補題も必要になります。

1. **`append_nil`**：空リストを後ろに連結しても変わらない（`append xs nil = xs`）
2. **`append_assoc`**：連結の結合律（`append (append xs ys) zs = append xs (append ys zs)`）

これから証明する補題と最終目標の依存関係は次のとおりです。

```text
append_nil    append_assoc
     ＼         ／
     reverse_append
           ↓
     reverse_reverse（最終目標）
```

複雑なプログラムを小さな関数に分割するのと同じように、**「本命の証明で詰まった場所から逆算して、再利用可能な小さな補題を設計する」**のが、実践の定理証明で最も重要なスキルです！

## 10.2 3つの補題を積み上げる

第9章の自然数 `MyNat` の帰納法とまったく同じ要領で、3つの補題を順に証明してみましょう。

```lean play:myList
-- 補題1：xs ++ [] = xs（MyNat.add_zero と同じ形！）
theorem MyList.append_nil {α : Type} (xs : MyList α) :
    MyList.append xs .nil = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.append]
    rw [ih]

-- 補題2：(xs ++ ys) ++ zs = xs ++ (ys ++ zs)（MyNat.add_assoc と同じ形！）
theorem MyList.append_assoc {α : Type} (xs ys zs : MyList α) :
    MyList.append (MyList.append xs ys) zs = MyList.append xs (MyList.append ys zs) := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.append]
    rw [ih]

-- 補題3：reverse (xs ++ ys) = reverse ys ++ reverse xs
theorem MyList.reverse_append {α : Type} (xs ys : MyList α) :
    MyList.reverse (MyList.append xs ys) =
      MyList.append (MyList.reverse ys) (MyList.reverse xs) := by
  induction xs with
  | nil =>
    dsimp [MyList.append, MyList.reverse]
    rw [MyList.append_nil]
  | cons x xs ih =>
    dsimp [MyList.append, MyList.reverse]
    rw [ih]
    rw [MyList.append_assoc]
```

気づきましたか？  
`MyList.append_nil` は第9章の `MyNat.add_zero` と、`MyList.append_assoc` は `MyNat.add_assoc` と**ほぼ同じ証明構造**になっています！  
データ構造が自然数からリストに変わっても、構造的帰納法の考え方はそのまま通用します。

## 10.3 最終目標：`reverse (reverse xs) = xs` の証明！

3つの補題が揃ったので、いよいよ最終定理を証明しましょう。  
下のステップ解説で、各タクティクによってゴールがどう解けていくかをじっくり追ってみてください！

<InfoviewStep v-bind="step10" />

たった数行の補題と帰納法で、**「どんな型の、どんな長さのリストであっても、`reverse` を2回かけたら必ず元に戻る」**ことが機械的に証明できました！

---

<script setup>
const step10 = {
  title: 'MyList.reverse (MyList.reverse xs) = xs の証明',
  fileName: '10_3_steps.lean',
  prelude: 'myListWithLemmas',
  playgroundCode: `theorem MyList.reverse_reverse {α : Type} (xs : MyList α) :
    MyList.reverse (MyList.reverse xs) = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]
    rw [MyList.reverse_append]
    rw [ih]
    rfl`,
  steps: [
    {
      label: 'induction xs で分岐',
      code: `theorem MyList.reverse_reverse {α : Type} (xs : MyList α) :
    MyList.reverse (MyList.reverse xs) = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>`,
      highlightLines: [3, 4, 5, 6],
      tacticState: `case cons
α : Type
x : α
xs : MyList α
ih : MyList.reverse (MyList.reverse xs) = xs
⊢ MyList.reverse (MyList.reverse (MyList.cons x xs)) = MyList.cons x xs`,
      note: 'nil ケースは rfl で終了。cons ケースには帰納法の仮定 ih : reverse (reverse xs) = xs が与えられます。',
    },
    {
      label: '内側の reverse を定義展開',
      code: `theorem MyList.reverse_reverse {α : Type} (xs : MyList α) :
    MyList.reverse (MyList.reverse xs) = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]`,
      highlightLines: [7],
      tacticState: `case cons
α : Type, x : α, xs : MyList α
ih : MyList.reverse (MyList.reverse xs) = xs
⊢ MyList.reverse (MyList.append (MyList.reverse xs) (MyList.cons x MyList.nil)) = MyList.cons x xs`,
      note: 'dsimp [MyList.reverse] で内側の reverse (cons x xs) を append (reverse xs) (cons x nil) に展開しました。',
    },
    {
      label: '補題 reverse_append を適用',
      code: `theorem MyList.reverse_reverse {α : Type} (xs : MyList α) :
    MyList.reverse (MyList.reverse xs) = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]
    rw [MyList.reverse_append]`,
      highlightLines: [8],
      tacticState: `case cons
α : Type, x : α, xs : MyList α
ih : MyList.reverse (MyList.reverse xs) = xs
⊢ MyList.append (MyList.reverse (MyList.cons x MyList.nil)) (MyList.reverse (MyList.reverse xs)) = MyList.cons x xs`,
      note: '補題 MyList.reverse_append で外側の reverse を中へ配ると、右側に reverse (reverse xs) が現れました！',
    },
    {
      label: '帰納法の仮定 ih で書き換え',
      code: `theorem MyList.reverse_reverse {α : Type} (xs : MyList α) :
    MyList.reverse (MyList.reverse xs) = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]
    rw [MyList.reverse_append]
    rw [ih]`,
      highlightLines: [9],
      tacticState: `case cons
α : Type, x : α, xs : MyList α
ih : MyList.reverse (MyList.reverse xs) = xs
⊢ MyList.append (MyList.reverse (MyList.cons x MyList.nil)) xs = MyList.cons x xs`,
      note: 'rw [ih] により reverse (reverse xs) が xs になりました！残りの左辺の reverse (cons x nil) は要素1個のリストなので、定義展開だけで cons x nil になり、append (cons x nil) xs は cons x xs に簡約されます！',
    },
    {
      label: 'rfl で証明完了！',
      code: `theorem MyList.reverse_reverse {α : Type} (xs : MyList α) :
    MyList.reverse (MyList.reverse xs) = xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]
    rw [MyList.reverse_append]
    rw [ih]
    rfl`,
      highlightLines: [10],
      tacticState: `No goals
（すべての型 α とすべてのリスト xs について証明完了！）`,
      note: 'rfl で閉じて証明完了です！おめでとうございます！',
    },
  ],
}

const ex10_1 = {
  title: '演習 10.1：連結したリストの長さは長さの和に等しい',
  prompt: '任意のリスト xs, ys : MyList α に対して、MyList.length (MyList.append xs ys) = MyNat.add (MyList.length xs) (MyList.length ys) を証明してください。',
  prelude: 'myList',
  starterCode: `theorem MyList.length_append {α : Type} (xs ys : MyList α) :
    MyList.length (MyList.append xs ys) =
      MyNat.add (MyList.length xs) (MyList.length ys) := by
  sorry`,
  hint: 'xs について induction xs を行います。nil ケースは rfl、cons x xs ih ケースは dsimp [MyList.append, MyList.length, MyNat.add] のあと rw [ih] で閉じられます！',
  solutionCode: `theorem MyList.length_append {α : Type} (xs ys : MyList α) :
    MyList.length (MyList.append xs ys) =
      MyNat.add (MyList.length xs) (MyList.length ys) := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.append, MyList.length, MyNat.add]
    rw [ih]`,
  solutionNote: '第2章で MyNat.add と MyList.append の両方を第1引数再帰で定義しておいたおかげで、とても気持ちよく簡約が進みます！',
}

const ex10_2 = {
  title: '演習 10.2：逆順にしてもリストの長さは変わらない',
  prompt: '任意のリスト xs : MyList α に対して、MyList.length (MyList.reverse xs) = MyList.length xs を証明してください。（必要な補題もすでに用意してあります。）',
  prelude: 'myList',
  starterCode: `theorem MyNat.add_zero (n : MyNat) : MyNat.add n .zero = n := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [MyNat.add]; rw [ih]

theorem MyNat.add_succ (n m : MyNat) :
    MyNat.add n (.succ m) = .succ (MyNat.add n m) := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [MyNat.add]; rw [ih]

theorem MyList.length_append {α : Type} (xs ys : MyList α) :
    MyList.length (MyList.append xs ys) =
      MyNat.add (MyList.length xs) (MyList.length ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => dsimp [MyList.append, MyList.length, MyNat.add]; rw [ih]

theorem MyList.length_reverse {α : Type} (xs : MyList α) :
    MyList.length (MyList.reverse xs) = MyList.length xs := by
  sorry`,
  hint: 'induction xs で進めます。cons x xs ih ケースで dsimp [MyList.reverse] のあと rw [MyList.length_append] と rw [ih] を使うと、MyNat.add (MyList.length xs) (.succ .zero) = .succ (MyList.length xs) の形になります。あとは MyNat.add_succ と MyNat.add_zero を使えばゴールに届きます！',
  solutionCode: `theorem MyNat.add_zero (n : MyNat) : MyNat.add n .zero = n := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [MyNat.add]; rw [ih]

theorem MyNat.add_succ (n m : MyNat) :
    MyNat.add n (.succ m) = .succ (MyNat.add n m) := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [MyNat.add]; rw [ih]

theorem MyList.length_append {α : Type} (xs ys : MyList α) :
    MyList.length (MyList.append xs ys) =
      MyNat.add (MyList.length xs) (MyList.length ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => dsimp [MyList.append, MyList.length, MyNat.add]; rw [ih]

theorem MyList.length_reverse {α : Type} (xs : MyList α) :
    MyList.length (MyList.reverse xs) = MyList.length xs := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    dsimp [MyList.reverse]
    rw [MyList.length_append]
    dsimp [MyList.length]
    rw [ih]
    rw [MyNat.add_succ]
    rw [MyNat.add_zero]`,
  solutionNote: '第2章の MyNat / MyList、第8章の等式、第9章の自然数補題、第10章のリスト補題がすべて1つの証明に結集しました！',
}
</script>

## 章末ハンズオン演習（総仕上げ！）

ここまで学んだ `MyNat` と `MyList` の知識を総動員して、あと2つのプログラムの性質を証明してみましょう！

<ExerciseBox v-bind="ex10_1" />

<ExerciseBox v-bind="ex10_2" />

---

## おわりに：これから先の世界へ

全10章の完走、お疲れさまでした！  
ここまでで、あなたは次のすべてを自分の手を動かして通り抜けてきました。

1. Lean 4 の関数型プログラミングと代数的データ型（自作の `MyNat`・`MyList`）
2. 形式体系と健全性・意味論的完全性・メタ理論の考え方
3. カリー＝ハワード対応（命題＝型、証明＝値）
4. 証明項のベタ書きと、穴に対する**型推論の有難み**
5. タクティクによる対話的証明
6. 依存型（Π型・Σ型）と、それによる述語論理（`∀`, `∃`）・等式（`=`）の表現
7. 構造的帰納法と補題の設計による、自然数・リスト操作プログラムの正しさの機械的証明

### 次のステップとしておすすめの公式リソース

- **[Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/)**：Lean 4 を本格的なプログラミング言語（モナド、IO、型クラスなど）としてさらに深掘りしたい方へ。
- **[Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/)**：Lean 4 の定理証明（古典論理、高度なタクティク、帰納的述語など）を体系的に学びたい方へ。
- **[Lean 4 公式ドキュメント / Mathlib](https://leanprover-community.github.io/)**：標準ライブラリの `Nat`・`List` や、広大な数学ライブラリ Mathlib の世界へ。

この教材で培った「型として仕様を書き、型推論と対話しながら証明を組み立てる」感覚は、Lean 4 だけでなく、日常の静的型付けプログラミングにおける設計力にもきっと活きてくるはずです。
