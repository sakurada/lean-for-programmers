# 第2章：代数的データ型と再帰プログラミング

この章では、Lean 4 で独自のデータ型を定義する方法（`inductive`）と、パターンマッチ・再帰を使ったプログラミングを学びます。

::: info なぜ自然数とリストを「自作」するのか？
Lean 4 の標準ライブラリには、あらかじめ実用的な自然数 `Nat` やリスト `List` が用意されています（第1章でも `Nat` を使いました）。

しかし本教材では、あえて**自作の自然数型 `MyNat` と自作のリスト型 `MyList` を定義して進めます**。その理由は次の2つです。
1. データ型が「コンストラクタの組み合わせだけ」でどう作られているかを手を動かして理解できる。
2. 後半の証明編（第9〜10章）で、標準ライブラリの既存定理に頼らず、**自分で書いた定義そのものから素直に性質を証明する**体験ができる。
:::

## 2.1 帰納的データ型（`inductive`）の基本

Lean 4 で新しいデータ型を定義するには `inductive` を使います（Rust の `enum`、TypeScript の判別共用体、Haskell/OCaml の代数的データ型に相当します）。

まずは簡単な列挙型から見てみましょう。

```lean play
-- 曜日を表す帰納的データ型 Weekday を定義する
-- この型の値として sunday 〜 saturday の 7 つの定数を宣言している
inductive Weekday where
  | sunday    : Weekday
  | monday    : Weekday
  | tuesday   : Weekday
  | wednesday : Weekday
  | thursday  : Weekday
  | friday    : Weekday
  | saturday  : Weekday
  deriving Repr, BEq

-- Weekday 型の値を受け取り、週末の曜日かどうかを Bool で返す関数
def isWeekend (d : Weekday) : Bool :=
  match d with                  -- 帰納的データ型 Weekday の値でパターンマッチする
  | Weekday.sunday   => true
  | Weekday.saturday => true
  | _                => false   -- それ以外の曜日（月〜金）

#eval isWeekend Weekday.sunday
#eval isWeekend Weekday.wednesday
```

この `Weekday` の例には、帰納的データ型（`inductive`）の 3 つの基本ルールが表れています。

1. **値（定数や関数）の宣言を並べて定義する**：`where` の下に `| sunday : Weekday` から `| saturday : Weekday` まで、値を作るための宣言（**コンストラクタ**）を並べることで型を定義します。この例はすべて定数ですが、次の 2.2 節では引数を受け取って新しい値を作る関数型のコンストラクタも登場します。
2. **宣言した値の組み合わせ以外では作れない**：`Weekday` 型の値はここで宣言した 7 つの定数に限られ、それ以外の値は存在しません。だからこそ、`isWeekend` の `match ... with` のように場合分けを書くとき、コンパイラが「すべてのケースを漏れなく扱っているか（網羅性チェック）」を静的に検証できます。
3. **`型名.名前` のドット記法でアクセスする**：定義内で宣言した値は型名と同じ名前空間の下に置かれるため、`match` のパターンや関数呼び出しでは `Weekday.sunday`・`Weekday.wednesday` のようにドット記法でアクセスします。

また、上のコードには次の 2 点も含まれています。

- `deriving Repr, BEq` を付けておくと、`#eval` での表示（`Repr`）と `==` による比較（`BEq`）が自動生成されます。
- `match ... with` は網羅性チェックが行われ、ケースの書き漏れがあるとコンパイルエラーになります（`_` は「それ以外のすべて」を受けるワイルドカードです）。

::: tip 関数型プログラミングのどの機能？
`inductive` は**代数的データ型（直和型）**の定義、`match` は**パターンマッチ**、`deriving` は**型クラスのインスタンス自動導出**にあたります（後の2つは Rust の `match` / `#[derive]`、Haskell の `case` / `deriving` に相当）。
:::

## 2.2 自作の自然数 `MyNat`

いよいよ自然数をゼロから定義します。数学のペアノの公理にならい、自然数は次の2通りだけで構成されます。

- `zero`：0
- `succ n`：ある自然数 `n` の「次の数」（`n + 1`）

たとえば `0` は `zero`、`1` は `succ zero`、`2` は `succ (succ zero)`、`3` は `succ (succ (succ zero))` です。

```lean play
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr, BEq

-- 値を作ってみよう
def zero  : MyNat := MyNat.zero
def one   : MyNat := MyNat.succ MyNat.zero
def two   : MyNat := MyNat.succ one
def three : MyNat := MyNat.succ two

-- 確認用：標準の Nat に変換して見やすくする補助関数
def MyNat.toNat : MyNat → Nat
  | .zero   => 0
  | .succ n => 1 + MyNat.toNat n

#eval three
#eval three.toNat
```

::: tip パターンマッチの省略記法
`def MyNat.toNat : MyNat → Nat` のように引数名を書かずにいきなり `| .zero => ...` と書くのは、パターンマッチを行う関数の省略記法です。
:::

### 3種類のドット記法と「先頭ドット記法」 {#leading-dot-notation}

上のコードには、ドット（`.`）を使った記法が 3 種類登場しました。役割の違いを整理しておきましょう。

| 記法 | 例 | 意味 |
| --- | --- | --- |
| 完全修飾名 | `MyNat.zero` | 名前空間（型名）を明示した呼び出し |
| **先頭ドット記法**（Leading Dot Notation） | `.zero` | **期待される型**から名前を自動解決する省略記法 |
| 一般化フィールド記法 | `three.toNat` | 名前空間 `MyNat.` の関数をメソッド風に呼び出す記法 |

このうち `.zero` や `.succ` のような書き方は**先頭ドット記法（Leading Dot Notation）**と呼ばれます。  
現在のスコープや名前空間ではなく、**その位置に期待される型（Expected Type）**を利用して名前を解決するのがポイントです。

先頭ドット記法はパターンマッチだけでなく、通常の式や関数の引数でも、期待される型が定まる文脈であれば使えます（第7章や第8章でも頻繁に登場します）。

```lean play:myNat
def a : MyNat := .zero       -- 期待される型が MyNat → MyNat.zero
def b : Nat   := .zero       -- 期待される型が Nat   → Nat.zero

-- 関数の引数でも、仮引数の型から期待される型が決まるため使える
def isZero (n : MyNat) : Bool := n == .zero
#eval isZero .zero           -- true
#eval isZero (.succ .zero)   -- false

#check (.zero : MyNat)       -- MyNat.zero : MyNat
#check MyNat.zero            -- MyNat.zero : MyNat
-- #check .zero              -- 期待される型が不明なためエラー
```

最後の `-- #check .zero` は、どの型の `.zero` なのか推論できないためコメントアウトを外すとエラーになります。

### 自然数の加算 `MyNat.add` と乗算 `MyNat.mul`

再帰を使って加算と乗算を実装しましょう。加算は**第1引数でパターンマッチ**して定義します。

- `0 + m = m`
- `(n + 1) + m = (n + m) + 1`

```lean play
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr, BEq

def MyNat.toNat : MyNat → Nat
  | .zero   => 0
  | .succ n => 1 + MyNat.toNat n

def MyNat.add : MyNat → MyNat → MyNat
  | .zero, m   => m
  | .succ n, m => .succ (MyNat.add n m)

def MyNat.mul : MyNat → MyNat → MyNat
  | .zero, _   => .zero
  | .succ n, m => MyNat.add m (MyNat.mul n m)

def two   : MyNat := .succ (.succ .zero)
def three : MyNat := .succ two

#eval (MyNat.add two three).toNat   -- 5
#eval (MyNat.mul two three).toNat   -- 6
```

この「第1引数で分解して再帰する」という構造が、第9章で `MyNat.add` の性質を証明するときにそのまま鍵になります！

## 2.3 自作のリスト `MyList`

次に、任意の型 `α` の要素を並べる連結リスト `MyList α` を定義します（`α`, `β` はエディタで `\a`, `\b` を打って変換できます。`T` のような普通の英字でも構いません）。  
他の言語のジェネリクス（`List<T>`）と同じように、型パラメータ `(α : Type)` を受け取ります（ここで `Type` は「`Nat` や `String` のようなデータ型そのものを表す型（型の型）」を意味します。詳しくは第4章で説明します）。

- `nil`：空リスト `[]`
- `cons x xs`：先頭要素 `x` と残りのリスト `xs` をつなげたリスト `x :: xs`

`cons` は連結リストの「セル」（先頭要素と、次のセルへの参照）です。`[1, 2, 3]` は 3 つのセルを `nil` までつないだもので、標準の `List` では `1 :: 2 :: 3 :: []`（`::` は右結合）の略記です。

```
.cons 1 (.cons 2 (.cons 3 .nil))      -- MyList
1 :: 2 :: 3 :: []  =  [1, 2, 3]       -- 標準の List

[ 1 | ● ]──▶ [ 2 | ● ]──▶ [ 3 | ● ]──▶ nil
```

```lean play:myNat
inductive MyList (α : Type) where
  | nil  : MyList α
  | cons : α → MyList α → MyList α
  deriving Repr, BEq

-- 確認用：標準の List に変換して見やすくする補助関数
def MyList.toList {α : Type} : MyList α → List α
  | .nil       => []
  | .cons x xs => x :: MyList.toList xs

-- リストの長さ（返り値は自作の MyNat）
def MyList.length {α : Type} : MyList α → MyNat
  | .nil       => .zero
  | .cons _ xs => .succ (MyList.length xs)

-- 2つのリストを連結する append
def MyList.append {α : Type} : MyList α → MyList α → MyList α
  | .nil, ys       => ys
  | .cons x xs, ys => .cons x (MyList.append xs ys)

-- リストを逆順にする reverse
def MyList.reverse {α : Type} : MyList α → MyList α
  | .nil       => .nil
  | .cons x xs => MyList.append (MyList.reverse xs) (.cons x .nil)

-- 実際に動かしてみよう
def xs : MyList Nat := .cons 1 (.cons 2 (.cons 3 .nil))
def ys : MyList Nat := .cons 4 (.cons 5 .nil)

#eval (MyList.append xs ys).toList             -- [1, 2, 3, 4, 5]
#eval (MyList.reverse xs).toList               -- [3, 2, 1]
#eval (MyList.reverse (MyList.reverse xs)).toList  -- [1, 2, 3]
```

::: tip `{α : Type}` の波括弧はなに？
波括弧 `{α : Type}` は**暗黙引数（implicit argument）**を表します。関数を呼び出すときに `MyList.append Nat xs ys` のように型を毎回書かなくても、引数 `xs` の型 `MyList Nat` から型推論が `α = Nat` を自動で補完してくれます。  
この「型も値と同じように関数の引数として渡せる」という仕組みは、第7章（依存型）で改めて深く掘り下げます。
:::

`(MyList.reverse (MyList.reverse xs)).toList` の結果が元の `[1, 2, 3]` と一致しましたね。  
テストケースでは1つの例しか確かめられませんが、**第10章では「任意の型 `α` の、任意のリスト `l : MyList α` に対して `MyList.reverse (MyList.reverse l) = l` が必ず成り立つ」ことを数学的に証明します**！

## 2.4 Lean が要求する「停止性」

通常のプログラミング言語（TypeScript, Rust, Haskell など）と Lean 4 の大きな違いの1つに、**停止性チェック（全関数性）**があります。

次のコードのように、再帰呼び出しで引数が小さくならない（無限ループする）関数を書くと、Lean 4 はコンパイルエラーにします。

```lean play
-- 以下は停止性が保証できないためエラーになります
-- def infiniteLoop (n : Nat) : Nat :=
--   infiniteLoop n

-- 構造的に「より小さい部分木」に対して再帰すれば OK
def countDown : Nat → Nat
  | 0     => 0
  | n + 1 => countDown n

#eval countDown 10
```

`infiniteLoop` のコメントアウトを外して Lean 4 Web で試してみてください。`fail to show termination` というエラーが出るはずです。

::: info なぜ Lean は無限ループを許さないのか？
プログラミング言語としては「ちょっと厳しい制約だな」と感じるかもしれません。  
しかし実はこれ、**「Lean を論理の証明システムとして壊さないため」**に不可欠な仕組みです。もし無限ループが許されると「どんな嘘の命題でも証明できてしまう」という致命的なバグが起きます。その理由は第4章でハッキリ分かります！
:::

---

<script setup>
const ex2_1 = {
  title: '演習 2.1：MyNat の2倍関数と1つ前の数',
  prompt: '自作自然数 MyNat に対して、値を2倍にする MyNat.double と、1つ前の数（0 のときは 0）を返す MyNat.pred を実装してください。',
  prelude: 'myNat',
  starterCode: `def MyNat.double : MyNat → MyNat
  | .zero   => sorry
  | .succ n => sorry

def MyNat.pred : MyNat → MyNat
  | .zero   => sorry
  | .succ n => sorry

def two : MyNat := .succ (.succ .zero)
#eval MyNat.double two   -- succ (succ (succ (succ zero))) になるはず
#eval MyNat.pred two     -- succ zero になるはず`,
  hint: 'double (.succ n) は 2*(n+1) = 2*n + 2 なので、.succ (.succ (MyNat.double n)) と書けます。',
  solutionCode: `def MyNat.double : MyNat → MyNat
  | .zero   => .zero
  | .succ n => .succ (.succ (MyNat.double n))

def MyNat.pred : MyNat → MyNat
  | .zero   => .zero
  | .succ n => n

def two : MyNat := .succ (.succ .zero)
#eval MyNat.double two
#eval MyNat.pred two`,
  solutionNote: 'MyNat.double は MyNat.add n n としても書けますが、直接再帰で定義しておくと構造がシンプルになります。',
}

const ex2_2 = {
  title: '演習 2.2：MyList の map 関数',
  prompt: 'リストの各要素に関数 f : α → β を適用する高階関数 MyList.map を実装してください。',
  prelude: 'myList',
  starterCode: `def MyList.map {α β : Type} (f : α → β) : MyList α → MyList β
  | .nil       => sorry
  | .cons x xs => sorry

def sample : MyList Nat := .cons 1 (.cons 2 (.cons 3 .nil))
#eval (MyList.map (fun x => x * 10) sample).toList  -- [10, 20, 30] になるはず`,
  hint: '.nil のときは .nil、.cons x xs のときは先頭に f x を置き、残りに MyList.map f xs を再帰適用します。',
  solutionCode: `def MyList.map {α β : Type} (f : α → β) : MyList α → MyList β
  | .nil       => .nil
  | .cons x xs => .cons (f x) (MyList.map f xs)

def sample : MyList Nat := .cons 1 (.cons 2 (.cons 3 .nil))
#eval (MyList.map (fun x => x * 10) sample).toList  -- [10, 20, 30]`,
  solutionNote: '引数の xs が再帰呼び出しごとに構造的に小さくなるため、Lean の停止性チェッカーを問題なく通過します。',
}
</script>

## 章末ハンズオン演習

<ExerciseBox v-bind="ex2_1" />

<ExerciseBox v-bind="ex2_2" />

---

## まとめ

- `inductive` で代数的データ型を定義し、`match` と再帰で操作する。
- 本教材では学習のため、標準の `Nat`/`List` ではなく自作の `MyNat` と `MyList` を使い続ける。
- Lean 4 はすべての再帰関数に停止性（全関数性）を要求する。

ここまでで Lean 4 でのプログラミングの土台ができました。  
次の [第3章：論理的な議論の形式化とは何か](/chapters/03-formalization) では、いったんコードから離れて、「そもそも数学の証明をコンピュータで扱う（形式化する）とはどういうことか」という全体像を掴みます。
