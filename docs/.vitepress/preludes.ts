// Lean 4 Web (live.lean-lang.org) へ渡す共通プレリュード定義
// 記事中のコードブロックでは必要な部分だけスッキリ表示しつつ、
// 「Lean 4 Web で開く」ボタンでは単体でそのまま動くように先頭へ自動付与します。

export const PRELUDES: Record<string, string> = {
  myNat: `-- === 前提定義（第2章で作成した自作自然数 MyNat） ===
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr, BEq

def MyNat.add : MyNat → MyNat → MyNat
  | .zero, m => m
  | .succ n, m => .succ (MyNat.add n m)

def MyNat.mul : MyNat → MyNat → MyNat
  | .zero, _ => .zero
  | .succ n, m => MyNat.add m (MyNat.mul n m)
-- === ここから本題 ===

`,

  myList: `-- === 前提定義（第2章で作成した自作リスト MyList） ===
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr, BEq

def MyNat.add : MyNat → MyNat → MyNat
  | .zero, m => m
  | .succ n, m => .succ (MyNat.add n m)

inductive MyList (α : Type) where
  | nil : MyList α
  | cons : α → MyList α → MyList α
  deriving Repr, BEq

def MyList.toList {α : Type} : MyList α → List α
  | .nil => []
  | .cons x xs => x :: MyList.toList xs

def MyList.length {α : Type} : MyList α → MyNat
  | .nil => .zero
  | .cons _ xs => .succ (MyList.length xs)

def MyList.append {α : Type} : MyList α → MyList α → MyList α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (MyList.append xs ys)

def MyList.reverse {α : Type} : MyList α → MyList α
  | .nil => .nil
  | .cons x xs => MyList.append (MyList.reverse xs) (.cons x .nil)
-- === ここから本題 ===

`,

  myListWithLemmas: `-- === 前提定義（MyList と基本補題） ===
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr, BEq

def MyNat.add : MyNat → MyNat → MyNat
  | .zero, m => m
  | .succ n, m => .succ (MyNat.add n m)

inductive MyList (α : Type) where
  | nil : MyList α
  | cons : α → MyList α → MyList α
  deriving Repr, BEq

def MyList.toList {α : Type} : MyList α → List α
  | .nil => []
  | .cons x xs => x :: MyList.toList xs

def MyList.length {α : Type} : MyList α → MyNat
  | .nil => .zero
  | .cons _ xs => .succ (MyList.length xs)

def MyList.append {α : Type} : MyList α → MyList α → MyList α
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (MyList.append xs ys)

def MyList.reverse {α : Type} : MyList α → MyList α
  | .nil => .nil
  | .cons x xs => MyList.append (MyList.reverse xs) (.cons x .nil)

theorem MyList.append_nil {α : Type} (xs : MyList α) :
    MyList.append xs .nil = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp [MyList.append]
    rw [ih]

theorem MyList.append_assoc {α : Type} (xs ys zs : MyList α) :
    MyList.append (MyList.append xs ys) zs = MyList.append xs (MyList.append ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp [MyList.append]
    rw [ih]

theorem MyList.reverse_append {α : Type} (xs ys : MyList α) :
    MyList.reverse (MyList.append xs ys) = MyList.append (MyList.reverse ys) (MyList.reverse xs) := by
  induction xs with
  | nil =>
    dsimp [MyList.append, MyList.reverse]
    rw [MyList.append_nil]
  | cons x xs ih =>
    dsimp [MyList.append, MyList.reverse]
    rw [ih]
    rw [MyList.append_assoc]
-- === ここから本題 ===

`,
}

// 前提定義（プレリュード）を先頭に付けた、単体で実行できる Lean 4 ソース全体を返す
export function buildLeanSource(code: string, preludeKey?: string): string {
  const prefix = preludeKey && PRELUDES[preludeKey] ? PRELUDES[preludeKey] : ''
  return `${prefix}${code.trim()}\n`
}

export function buildLeanWebUrl(code: string, preludeKey?: string): string {
  return `https://live.lean-lang.org/#code=${encodeURIComponent(buildLeanSource(code, preludeKey))}`
}

// Lean 4 Web が落ちているときでも手元（VS Code や `lean` コマンド）で試せるよう、
// 同じソースを .lean ファイルとしてダウンロードするための data URI を返す
export function buildLeanDownloadUrl(code: string, preludeKey?: string): string {
  return `data:text/plain;charset=utf-8,${encodeURIComponent(buildLeanSource(code, preludeKey))}`
}
