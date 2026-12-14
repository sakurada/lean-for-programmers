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

注目してほしいのは、**第1引数 `α` に渡される「値」そのものが `Nat` や `String` といった「型」であり、その `α` によって第2引数や返り値の型が決まっている**点です！  
たとえば `myId Nat 42` では `α` に型 `Nat` を渡すことで第2引数・返り値が `Nat` になり、`myId String "Lean"` では `α` に型 `String` を渡すことで `String` になります。

これは TypeScript や Rust のジェネリック関数（`fn id<T>(x: T) -> T`）と同じ「多相関数」ですが、Lean 4 では「型」も `Type` という型を持つ第一級の値として扱われるため、特別な `<T>` 構文を使わずに**ふつうの引数と同じ記法** `(α : Type) → α → α` で書けます。

実は、第2章の `MyList` も**型を引数に取る関数**になっています。少しややこしい言い方になりますが、`MyList` は「要素の型（たとえば `Nat`）」を引数に受け取って、「要素がその型であるリストの型（`MyList Nat`）」を返す関数（型コンストラクタ）です。実際に `#check MyList` で調べると `Type → Type` になっています。

```lean play:myList
#check MyList           -- MyList : Type → Type
#check MyList Nat       -- MyList Nat : Type
#check @MyList.reverse  -- {α : Type} → MyList α → MyList α
```

なお、ここまでの `MyList` や `myId` は**「型」を引数に取っているだけであり、まだ本来の依存型（値に依存する型）ではありません**（他言語のジェネリクスと同じ範囲です）。ただ、「型も関数で計算して返せる（`... → Type`）」というこの仕組みに慣れておくと、次の「値に依存する型」がそのまま自然に理解できます。

## 7.2 ジェネリクスを超える：「値」に依存する型

ここからがいよいよ本来の**依存型**です。Lean 4 が既存言語のジェネリクスを大きく超えるのは、**「型」だけでなく、普通の「値（`Bool` や `MyNat` など）」を受け取って型を返せる**点です！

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

`defaultValue` の型 `(b : Bool) → NatOrString b` のように、**引数の値によって返り値の型が決まる関数の型一般を「依存関数型（Π型 / Pi type）」と呼びます**（`b = true` のときは `Nat`、`b = false` のときは `String` になります）。

### 例2：長さを型に持つリスト `MyVec α n`

依存型プログラミングの最も有名な実用例が、**「要素数（長さ）を型の中に埋め込んだリスト（ベクトル）」**です。要するにやっていることは、「長さ 2 のベクトル」や「長さ 3 のベクトル」のように長さを型で区別できるデータ型を定義することです。もちろん、`Vec2` や `Vec3` のように「2」「3」と長さを直接指定して別々の型を定義すること自体は依存型がなくてもできます。しかしそれでは、「長さ `n` のベクトルと長さ `m` のベクトルを連結して、長さ `n + m` のベクトルを返す関数」のような**任意の長さに対して一般的に動く関数**を定義できません。依存型を使って長さを値（`MyNat`）として型に組み込むことで、こうした一般的な関数が書けるようになります。

ここでは、第2章で自作した連結リスト `MyList` を拡張して、長さも型で管理する自作の型 **`MyVec`**（`Vec` は Vector の略）を定義してみましょう。

通常の `MyList` は長さが異なってもすべて同じ型ですが、`MyVec` は**要素の型と長さの両方**で型が決まります（表中の `0`, `1`, `2` はそれぞれ `MyNat` の `.zero`, `.succ .zero`, `.succ (.succ .zero)` の略記です）。

| リストの中身 | 通常のリスト（第2章） | 長さを型に持つリスト（今回） |
| --- | --- | --- |
| `[]` | `MyList String` | `MyVec String 0` |
| `["Lean"]` | `MyList String` | `MyVec String 1` |
| `["Hello", "Lean"]` | `MyList String` | `MyVec String 2` |

第2章の `MyList` と見比べながら、`MyVec` の定義と使い方を見てみましょう。

```lean
-- （参考）第2章の通常の連結リスト：型引数は要素の型 α だけ
inductive MyList (α : Type) where
  | nil  : MyList α
  | cons : α → MyList α → MyList α
```

```lean play:myNat
-- 長さ n : MyNat も型に含めるように拡張した連結リスト MyVec
inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero                                   -- 空リスト：長さ 0
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n) -- 1要素追加：長さ n → n+1
  deriving Repr

-- 要素を増やすにつれて、型の長さも 0 → 1 → 2 と変わる
def v0 : MyVec String .zero                 := .nil
def v1 : MyVec String (.succ .zero)         := .cons "Lean" .nil
def v2 : MyVec String (.succ (.succ .zero)) := .cons "Hello" (.cons "Lean" .nil)

#check v2
#eval v2
```

`MyList` との違いを整理すると、次の 3 点がポイントです。

- **`MyVec` は要素の型と長さの両方から型を作る**：`MyList` が `Type → Type` だったのに対し、`MyVec` は要素の型 `α : Type` と長さ `n : MyNat` を受け取ってリストの型を作る型コンストラクタ（型族、`Type → MyNat → Type`）です。
- **`.nil` は長さ 0 のリストを作る**：空リストの型は常に `MyVec α .zero` になります。
- **`.cons` は長さを 1 つ増やす**：長さ `n` のリスト `MyVec α n` に 1 要素を追加すると、長さ `.succ n` のリスト `MyVec α (.succ n)` になります（`{n : MyNat}` は暗黙引数なので、渡したリストの型から自動で推論されます）。

このように `.nil`（長さ 0）→ `.cons "Lean" .nil`（長さ 1）→ `.cons "Hello" (.cons "Lean" .nil)`（長さ 2）と要素を積むだけで、型に含まれる長さも連動して変わります。

これがなぜ嬉しいのでしょうか？

まず、冒頭で触れた**「長さ `n` のベクトルと長さ `m` のベクトルを連結して、長さ `n + m` のベクトルを返す `append`」**を、任意の長さに対して一般的に定義できます。さらに、返り値の型に `MyNat.add n m` と書くことで、「連結後の長さが本当に `n + m` であること」まで型チェッカーが静的に保証してくれます（もし実装で要素を落としたり増やしすぎたりするとコンパイルエラーになります）。

```lean play:myNat
inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

-- 2つのベクトルを連結すると、長さも MyNat.add n m になることを型が保証！
def MyVec.append {α : Type} {n m : MyNat} :
    MyVec α n → MyVec α m → MyVec α (MyNat.add n m)
  | .nil, ys       => ys
  | .cons x xs, ys => .cons x (MyVec.append xs ys)

def v1 : MyVec Nat (.succ .zero) := .cons 10 .nil
def v2 : MyVec Nat (.succ (.succ .zero)) := .cons 20 (.cons 30 .nil)

#check MyVec.append v1 v2      -- 型に長さの和 MyNat.add ... が現れる
#eval MyVec.append v1 v2       -- 長さ 3 のベクトル
```

もう 1 つの大きな嬉しさが、**空リストに対する安全な `head`** です。  
依存型がない一般的なプログラミング言語でリストの先頭要素を取り出す `head` 関数を書く場合、空のリストが渡されたときに備えて、実行時にエラー（例外）を出すようにするか、`Option` 型や `null` のように空の場合に返す特別な値を決めておく必要があります。

ところが依存型を持つ `MyVec` を使えば、**「長さが 1 以上（`.succ n`）のベクトルしか受け取らない `head`」**を型で表現できます！

```lean play:myNat
inductive MyVec (α : Type) : MyNat → Type where
  | nil  : MyVec α .zero
  | cons : {n : MyNat} → α → MyVec α n → MyVec α (.succ n)
  deriving Repr

-- 長さが .succ n なので、.nil のケースはそもそも型的にあり得ない！
def MyVec.head {α : Type} {n : MyNat} : MyVec α (.succ n) → α
  | .cons x _ => x

def v2 : MyVec Nat (.succ (.succ .zero)) := .cons 20 (.cons 30 .nil)

#eval MyVec.head v2            -- 20
-- #eval MyVec.head (MyVec.nil : MyVec Nat .zero)  -- コンパイルエラーで弾かれる！
```

`MyVec.head` で `.nil` のケースを書いていないのに、Lean が網羅性エラー（パターンマッチですべての場合が網羅されていないときに発生するエラー）を出さないことに注目してください！  
Lean の型チェッカーが「引数の型は `MyVec α (.succ n)` だから、`.nil : MyVec α .zero` が来ることは絶対にない」と静的に証明してくれているのです。

## 7.3 依存ペア（Σ型）

依存関数型（Π型）が「関数型 `A → B` の依存版」だったのに対し、ペア型（`A × B`）の依存版を**依存ペア（Σ型 / Sigma type）**と呼びます。

ここでは例として、「ある長さ `n`」と「その長さを持つベクトル `MyVec Nat n`」をセットにした依存ペア `someVec` を定義してみましょう。`MyVec` は長さが異なると別の型になるため、そのままでは「長さが静的には決まらないベクトル」を 1 つの型として扱えません。依存ペアを使えば、長さを固定せずに値をまとめられるうえ、「1 つ目の値 `n` と 2 つ目のベクトルの長さが必ず一致している」という整合性も型で保証できます（たとえば条件に合う要素だけを抜き出す `filter` のように、結果の長さが入力次第で変わる関数の返り値などで活躍します）。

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

`someVec` の型 `(n : MyNat) × MyVec Nat n` では、**ペアの1つ目の要素の値 `n`（長さ）によって、ペアの2つ目の要素の型 `MyVec Nat n` が決まっています**！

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
