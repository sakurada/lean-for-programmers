# 第7章：依存型プログラミング入門

第6章までで、命題論理（`→`, `∧`, `∨`, `¬`）の証明をタクティクで書けるようになりました。  
しかし、ここまでの道具だけでは、第2章で作った自然数 `MyNat` やリスト `MyList` の性質を述べることができません。

- 「**任意の**自然数 `n` について、`add n zero = n`」
- 「**任意の**リスト `l` について、`reverse (reverse l) = l`」
- 「**ある**リストが存在して、長さが `3` である」

こうした「データ（値）に応じた命題」を型として表現するために必要になるのが、**依存型（Dependent Types）**です。  
まずは論理の話に入る前に、**依存型を使ったプログラミング**の世界を見てみましょう！

## 7.1 まずは身近な例から：多相型（型を引数に取る関数）

第2章で定義した多相リスト `MyList α` や、任意の型の値をそのまま返す恒等関数を思い出してみましょう。

```lean play:myList
-- 型 α を第1引数として受け取る関数（明示引数バージョン）
def myId (α : Type) (x : α) : α :=
  x

#eval myId Nat 42
#eval myId String "Lean"
#check myId
```

`#check myId` を実行すると、Infoview には次のように表示されます。

```text
myId (α : Type) (x : α) : α
```

注目してほしいのは、**第1引数 `α` の値によって、第2引数や返り値の「型」そのものが決まっている**点です！  
通常の関数型 `Nat → Nat` では、返り値の型は入力の値に関係なく常に `Nat` で固定されていました。一方 `myId` の型 `(α : Type) → α → α` では、後ろの型が前の引数 `α` に**依存**しています。

Lean 4 では、「型」も `Type` という型を持つ第一級の値です。実際、第2章の `MyList` の型を `#check MyList` で調べると `Type → Type`（型を受け取って型を返す関数）になっています。

```lean play:myList
#check MyList           -- MyList : Type → Type
#check MyList Nat       -- MyList Nat : Type
#check @MyList.reverse  -- {α : Type} → MyList α → MyList α
```

## 7.2 ジェネリクスを超える：「値」に依存する型

TypeScript や Rust のジェネリクスに慣れている方は、「型を引数に取るだけならジェネリクスと似てるな」と思うかもしれません。  
Lean 4 の依存型が既存言語のジェネリクスを大きく超えるのは、**「型」だけでなく、普通の「値（`Bool` や `MyNat` など）」にも型が依存できる**点です！

### 例1：`Bool` の値によって返り値の型が変わる関数

```lean play
-- Bool の「値」を受け取って「型」を返す関数！
-- （abbrev を使うと、型クラス推論のときも自動で展開されます）
abbrev NatOrString : Bool → Type
  | true  => Nat
  | false => String

-- 引数 b の値によって返り値の型が変わる「依存関数」！
def defaultValue (b : Bool) : NatOrString b :=
  match b with
  | true  => 0
  | false => "empty"

#check defaultValue         -- (b : Bool) → NatOrString b
#eval defaultValue true     -- 0      （型は Nat）
#eval defaultValue false    -- "empty"（型は String）
```

`defaultValue` の型 `(b : Bool) → NatOrString b` を**依存関数型（Π型 / Pi type）**と呼びます。  
`b = true` のときは返り値が `Nat`、`b = false` のときは返り値が `String` になることが、実行時ではなく**コンパイル時の型検査**で完全にチェックされます！

### 例2：長さを型に持つリスト `MyVec α n`

依存型プログラミングの最も有名な実用例が、**「要素数（長さ）を型の中に埋め込んだリスト（ベクトル）」**です。  
第2章で自作した自然数 `MyNat` を使って定義してみましょう。

```lean play:myNat
-- 長さ n : MyNat を型パラメータ（インデックス）として持つリスト
inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

-- 長さ 2 のベクトル（型の中に長さが書かれている！）
def v2 : MyVec String (.succ (.succ .zero)) :=
  .cons "Hello" (.cons "Lean" .nil)

#check v2
#eval v2
```

これがなぜ嬉しいのでしょうか？  
通常のリスト `MyList α` で先頭要素を取り出す `head` 関数を書くと、空リスト `nil` が渡される可能性があるため `Option α` を返すか例外を投げるしかありません。

ところが `MyVec` を使えば、**「長さが 1 以上（`.succ n`）のベクトルしか受け取らない `head`」**を型で表現できます！

```lean play:myNat
inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

-- 長さが .succ n なので、.nil のケースはそもそも型的にあり得ない！
def MyVec.head {α : Type} {n : MyNat} : MyVec α (.succ n) → α
  | .cons x _ => x

-- 2つのベクトルを連結すると、長さも MyNat.add n m になることを型が保証！
def MyVec.append {α : Type} {n m : MyNat} :
    MyVec α n → MyVec α m → MyVec α (MyNat.add n m)
  | .nil, ys       => ys
  | .cons x xs, ys => .cons x (MyVec.append xs ys)

def v1 : MyVec Nat (.succ .zero) := .cons 10 .nil
def v2 : MyVec Nat (.succ (.succ .zero)) := .cons 20 (.cons 30 .nil)

#eval MyVec.head v2            -- 20
#eval MyVec.append v1 v2       -- 長さ 3 のベクトル
-- #eval MyVec.head (MyVec.nil : MyVec Nat .zero)  -- コンパイルエラーで弾かれる！
```

`MyVec.head` で `.nil` のケースを書いていないのに Lean が網羅性エラーを出さないことに注目してください！  
Lean の型チェッカーが「引数の型は `MyVec α (.succ n)` だから、`.nil : MyVec α .zero` が来ることは絶対にない」と静的に証明してくれているのです。

## 7.3 依存ペア（Σ型）

依存関数型（Π型）が「関数型 `A → B` の依存版」だったのに対し、ペア型（`A × B`）の依存版を**依存ペア（Σ型 / Sigma type）**と呼びます。

```lean play:myNat
inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

-- 「ある長さ n : MyNat」と「その長さを持つベクトル MyVec Nat n」のペア
-- （⟨ ⟩ は半角の < > とは別の文字で、\< \> で入力します）
def someVec : (n : MyNat) × MyVec Nat n :=
  ⟨.succ (.succ .zero), .cons 1 (.cons 2 .nil)⟩

#check someVec      -- (n : MyNat) × MyVec Nat n
#eval someVec.1     -- 長さ（.succ (.succ .zero)）
#eval someVec.2     -- ベクトル本体
```

1つ目の値 `n` によって、2つ目の要素の型 `MyVec Nat n` が決まっています！

::: tip 次の章への予告（ここが最高に美しい！）
- 関数型 `A → B` の依存版 ＝ **依存関数型 `(x : A) → B x`** → これが論理学の **「任意の `x`（`∀`）」** になります！
- ペア型 `A × B` の依存版 ＝ **依存ペア `(x : A) × B x`** → これが論理学の **「ある `x` が存在して（`∃`）」** になります！
:::

---

<script setup>
const ex7_1 = {
  title: '演習 7.1：長さを1つ減らす MyVec.tail',
  prompt: '長さが 1 以上（.succ n）のベクトル MyVec α (.succ n) を受け取り、先頭を除いた残りのベクトル MyVec α n を返す MyVec.tail を実装してください。',
  prelude: 'myNat',
  starterCode: `inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

def MyVec.tail {α : Type} {n : MyNat} : MyVec α (.succ n) → MyVec α n :=
  sorry

def v2 : MyVec Nat (.succ (.succ .zero)) := .cons 10 (.cons 20 .nil)
#eval MyVec.tail v2`,
  hint: 'パターンマッチで | .cons _ xs => xs と書くだけです。MyVec α (.succ n) なので .nil のケースは不要です。',
  solutionCode: `inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

def MyVec.tail {α : Type} {n : MyNat} : MyVec α (.succ n) → MyVec α n
  | .cons _ xs => xs

def v2 : MyVec Nat (.succ (.succ .zero)) := .cons 10 (.cons 20 .nil)
#eval MyVec.tail v2`,
  solutionNote: '返り値の型が MyVec α n なので、誤って元のリストを返したり空リストを返したりすると型エラーで即座に検知されます。',
}

const ex7_2 = {
  title: '演習 7.2：長さを保つ MyVec.map',
  prompt: 'ベクトル MyVec α n の各要素に関数 f : α → β を適用し、長さが変わらないこと（返り値が MyVec β n であること）を型で保証する MyVec.map を実装してください。',
  prelude: 'myNat',
  starterCode: `inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

def MyVec.map {α β : Type} {n : MyNat} (f : α → β) : MyVec α n → MyVec β n
  | .nil       => sorry
  | .cons x xs => sorry

def v2 : MyVec Nat (.succ (.succ .zero)) := .cons 1 (.cons 2 .nil)
#eval MyVec.map (fun x => x * 10) v2`,
  hint: 'MyList.map と実装はまったく同じですが、型に長さ n が入っているため、要素を落としたり増やしたりするとコンパイルエラーになります。',
  solutionCode: `inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

def MyVec.map {α β : Type} {n : MyNat} (f : α → β) : MyVec α n → MyVec β n
  | .nil       => .nil
  | .cons x xs => .cons (f x) (MyVec.map f xs)

def v2 : MyVec Nat (.succ (.succ .zero)) := .cons 1 (.cons 2 .nil)
#eval MyVec.map (fun x => x * 10) v2`,
  solutionNote: '試しに .cons x xs のケースで .nil を返すように書き換えてみると、型チェッカーが長さの不一致をエラーとして教えてくれます！',
}
</script>

## 章末ハンズオン演習

<ExerciseBox v-bind="ex7_1" />

<ExerciseBox v-bind="ex7_2" />

---

## まとめ

- **依存型**とは、「型」や「値」に依存して型が決まる仕組み。
- 多相関数 `(α : Type) → α → α` も依存関数型（Π型）の一種であり、さらに `NatOrString b` や `MyVec α n` のように**値によって型が変わる**プログラミングができる。
- 依存型には大きく**依存関数型（Π型）**と**依存ペア（Σ型）**の2つがある。

次の [第8章：述語論理と等式の形式化](/chapters/08-predicate-logic) では、この依存関数型と依存ペアを使って **`∀`（任意の）**・**`∃`（存在する）**・**`=`（等式）** を Lean でどう表すのかを学びます！
