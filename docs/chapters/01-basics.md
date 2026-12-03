# 第1章：Lean 4 の基本と型システム

Lean 4 は定理証明支援系であると同時に、**強力な型システムと型推論を備えた純粋関数型プログラミング言語**でもあります。  
まずは「証明」のことは一旦脇に置き、Lean 4 を普通のプログラミング言語として触っていきましょう。

## 1.1 式・型・評価（`#check` と `#eval`）

Lean 4 には、式の型を調べる `#check` コマンドと、式を実行して結果を表示する `#eval` コマンドがあります。  
さっそく「▶ Lean 4 Web で開く」を押して、右側の Infoview に何が表示されるか確かめてみましょう。

```lean play
#check 42
#check "Hello, Lean!"
#check true
#check 1 + 2

#eval 1 + 2 * 3
#eval "Hello, " ++ "Lean 4!"
#eval if 3 < 5 then "small" else "large"
```

Infoview には次のように表示されます（カーソルを各行に合わせると、その行の結果が強調表示されます）。

- `42 : Nat`（`42` の型は自然数型 `Nat`）
- `"Hello, Lean!" : String`
- `true : Bool`

Lean 4 では `e : T` と書いて「式 `e` は型 `T` を持つ」と読みます。TypeScript や Rust の型注釈と同じ記法です。

::: tip `if ... then ... else ...` は「式」
Lean 4 の `if` は文（statement）ではなく**値を返す式（expression）**です。そのため `else` 節を省略することはできず、`then` 側と `else` 側は同じ型を返す必要があります。
:::

## 1.2 変数と関数の定義（`def`）

値や関数には `def` で名前を付けます。

```lean play
def greeting : String := "Hello"

def double (n : Nat) : Nat :=
  n * 2

def add (x : Nat) (y : Nat) : Nat :=
  x + y

#eval double 21
#eval add 10 32
#check double
#check add
```

関数呼び出しに括弧やカンマが不要で、スペース区切りで `add 10 32` と書く点に注目してください（Haskell や OCaml と同じスタイルです）。引数が複合式のときだけ `double (add 3 4)` のように括弧で囲みます。

### 型推論

Lean 4 には強力な**型推論**があります。返り値の型や、文脈から明らかな引数の型は省略できます。

```lean play
-- 返り値の型を省略しても Nat と推論される
def triple (n : Nat) := n * 3

-- 引数の型も演算子から推論されることがある
def addOne n := n + 1

#check triple
#check addOne
```

ただし、関数定義ではインターフェース（仕様）を明確にするため、特に最初は明示的に型を書いておくことをおすすめします。

## 1.3 カリー化と部分適用

先ほどの `#check add` の結果を Infoview で確認すると、次のように表示されているはずです。

```text
add (x y : Nat) : Nat
```

実は Lean 4（や Haskell / OCaml）の関数はすべて**1引数関数**であり、複数引数の関数は「関数を返す関数」として表現されます（**カリー化 / Currying**）。  
つまり `add` の型は `Nat → (Nat → Nat)` であり、矢印 `→` は**右結合**なので括弧を省略して `Nat → Nat → Nat` と書きます。

::: tip 矢印 `→` の入力方法
Lean 4 Web のエディタでは `\to` または `\r` と打って `Space` / `Tab` を押すと `→` に変換されます。また、**半角の `->` をそのまま書いても完全に同じ意味**として動作します（記号一覧は [はじめに](/setup#よく使う記号の入力方法) を参照）。
:::

そのため、引数を1つだけ渡す**部分適用**が自然にできます。

```lean play
def add (x : Nat) (y : Nat) : Nat := x + y

-- 引数を1つだけ渡すと「Nat を受け取って Nat を返す関数」が得られる
def add10 : Nat → Nat := add 10

#check add10
#eval add10 5
#eval add10 32
```

::: info なぜカリー化が大事なのか？
第4章以降で論理を学ぶと、関数型 `A → B` は「`A` ならば `B`」という命題に対応します。  
そのとき `A → B → C` は「`A` ならば（`B` ならば `C`）」、すなわち「`A` と `B` を仮定すると `C` が導ける」という形にそのまま対応します。今のうちに「矢印 `→` は右結合」に慣れておくと後がとても楽になります。
:::

## 1.4 無名関数（ラムダ式）と高階関数

名前を付けずに関数を作るには `fun ... => ...` を使います（JavaScript の `x => ...` や Rust の `|x| ...` に相当します）。

```lean play
#check fun (x : Nat) => x + 1
#eval (fun x => x * x) 6

-- 関数を引数に取る高階関数
def applyTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

#eval applyTwice (fun x => x + 3) 10   -- 16
#eval applyTwice (fun x => x * 2) 5    -- 20
```

関数同士を合成する関数も書いてみましょう。

```lean play
def composeNat (g : Nat → Nat) (f : Nat → Nat) : Nat → Nat :=
  fun x => g (f x)

def doubleThenAdd1 := composeNat (fun x => x + 1) (fun x => x * 2)

#eval doubleThenAdd1 10   -- 21
```

## 1.5 ローカル変数（`let`）とタプル（直積型）

式の途中で一時的な名前を付けたいときは `let` を使います。また、2つの値をペアにするタプル型 `A × B`（`×` は `\times` で入力、または `Prod A B`）も標準で用意されています。

```lean play
def squareSum (a b : Nat) : Nat :=
  let a2 := a * a
  let b2 := b * b
  a2 + b2

#eval squareSum 3 4  -- 25

-- タプル（ペア）の構築と取り出し
def pair : Nat × String := (42, "answer")
#check pair
#eval pair.1   -- 42
#eval pair.2   -- "answer"

def swap (p : Nat × String) : String × Nat :=
  (p.2, p.1)

#eval swap pair
```

タプル型 `A × B` は「`A` の値**かつ** `B` の値を持つ型」です。これも第4章で論理積 `P ∧ Q` を学ぶときの直接のヒントになります。

---

<script setup>
const ex1_1 = {
  title: '演習 1.1：高階関数と関数合成',
  prompt: '関数 f : Nat → Nat を3回適用する関数 applyThrice を定義し、x => x + 2 を 10 に3回適用した結果が 16 になることを #eval で確認してください。',
  starterCode: `def applyThrice (f : Nat → Nat) (x : Nat) : Nat :=
  sorry

#eval applyThrice (fun x => x + 2) 10`,
  hint: 'f を3回ネストして適用します。括弧を忘れずに f (f (f x)) と書きましょう。',
  solutionCode: `def applyThrice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f (f x))

#eval applyThrice (fun x => x + 2) 10  -- 16`,
  solutionNote: 'Lean の関数適用は左結合なので、f f f x と書くと ((f f) f) x になって型エラーになります。f (f (f x)) と括弧で囲むのがポイントです。',
}

const ex1_2 = {
  title: '演習 1.2：ペアを受け取る関数とカリー化',
  prompt: 'カリー化された関数 f : Nat → Nat → Nat を受け取り、ペア (Nat × Nat) を1つの引数として受け取る関数に変換する uncurryNat を実装してください。',
  starterCode: `def uncurryNat (f : Nat → Nat → Nat) : (Nat × Nat) → Nat :=
  sorry

#eval uncurryNat (fun x y => x * 10 + y) (3, 7)`,
  hint: '無名関数 fun p => ... でペア p : Nat × Nat を受け取り、p.1 と p.2 を f に渡します。',
  solutionCode: `def uncurryNat (f : Nat → Nat → Nat) : (Nat × Nat) → Nat :=
  fun p => f p.1 p.2

#eval uncurryNat (fun x y => x * 10 + y) (3, 7)  -- 37`,
  solutionNote: '(Nat × Nat) → Nat と Nat → Nat → Nat は互いに変換できます。論理学でも (P ∧ Q) → R と P → Q → R は同値になります！',
}
</script>

## 章末ハンズオン演習

<ExerciseBox v-bind="ex1_1" />

<ExerciseBox v-bind="ex1_2" />

---

## まとめ

- `#check` で式の型を調べ、`#eval` で式を評価できる。
- `def` で関数を定義し、`fun x => ...` で無名関数を書ける。
- 複数引数の関数はカリー化されており、矢印 `→` は右結合。
- ペアは `A × B` 型で、`.1` と `.2` で要素を取り出せる。

次の [第2章：代数的データ型と再帰プログラミング](/chapters/02-datatypes) では、`inductive` を使って独自のデータ型（自然数とリスト）を定義し、再帰関数を実装します。
