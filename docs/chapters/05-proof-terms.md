# 第5章：命題論理の証明と型推論の有難み

第4章で「命題は型であり、証明はその型を持つ値（項）である」ことを学びました。  
この章では、**タクティクを一切使わず、関数やコンストラクタをベタ書きして命題論理の証明項を作ってみます**。  
（**タクティク（Tactic）**とは、Lean で証明を組み立てるための命令のことで、英語で「戦術」という意味です。第6章で学ぶので、この章ではまだ使いません。）

そして実際に手を動かしながら、「ベタ書きの限界」と**「穴を空けたときに型推論がゴールを教えてくれる有難み」**を体験しましょう。

## 5.1 `theorem` と `example` で証明を書く

第4章で確認したとおり、命題（`Prop`）の証明を定義するときは **`theorem`**（名前を付けずにその場で試すときは **`example`**）を使います。構文は `def` と同じです。

第4章の後半では `variable (P Q : Prop)` を使って共通の命題変数を宣言しましたが、`theorem imp_self_demo (P : Prop) : ...` のように**定理の引数として `(P : Prop)` と書くと、その定理（や `example`）の中だけで使う命題を宣言できます**（`def` の引数と同じ書き方です）。

まずは基本的な命題を4つ、ベタ書きで証明してみましょう。

```lean play
-- 1. 恒等律：P ならば P（恒等関数そのもの！）
theorem imp_self_demo (P : Prop) : P → P :=
  fun hp => hp

-- 2. 三段論法：(P → Q) かつ (Q → R) ならば (P → R)（関数の合成！）
theorem imp_trans (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) :=
  fun hpq hqr hp => hqr (hpq hp)

-- 3. 連言の交換律：P ∧ Q ならば Q ∧ P（ペアの入れ替え！）
theorem and_comm_demo (P Q : Prop) : P ∧ Q → Q ∧ P :=
  fun h => And.intro h.right h.left

-- 4. 選言の交換律：P ∨ Q ならば Q ∨ P（直和型のパターンマッチ！）
theorem or_comm_demo (P Q : Prop) : P ∨ Q → Q ∨ P :=
  fun h =>
    match h with
    | Or.inl hp => Or.inr hp
    | Or.inr hq => Or.inl hq
```

::: tip 論理記号の結合の強さ
論理記号は **`¬` ＞ `∧` ＞ `∨` ＞ `→`** の順に強く結びつきます（掛け算 `*` が足し算 `+` より先に計算されるのと同じです）。そのため `P ∨ Q → Q ∨ P` は `(P ∨ Q) → (Q ∨ P)`、`P ∧ Q → Q ∧ P` は `(P ∧ Q) → (Q ∧ P)` と読みます。別の読み方をさせたいときは `()` で囲みます。
:::

1つずつ「何がどの型を持っているか」を追ってみましょう。ポイントは、**「`A → B` の証明とは、`A` の証明を引数に取って `B` の証明を返す関数を定義すること」**だという点です（変数名の `h` は「仮定 / hypothesis」の頭文字で、Lean でよく使われる慣例です）。

- **`imp_self_demo`（`P → P`）**：`P` の証明 `hp : P` を受け取り、そのまま `hp` を返す関数です。
- **`imp_trans`（`(P → Q) → (Q → R) → (P → R)`）**：第1章のカリー化と同じように、次の3つの証明を順に引数として受け取り、最終的に `R` の証明を返す関数を定義しています。
  - `hpq : P → Q`（「`P` ならば `Q`」の証明＝`P` の証明を受け取って `Q` の証明を返す関数）
  - `hqr : Q → R`（「`Q` ならば `R`」の証明＝`Q` の証明を受け取って `R` の証明を返す関数）
  - `hp : P`（`P` の証明）
  - まず関数 `hpq` に引数として `hp`（`P` の証明）を渡した `hpq hp` を計算すると、返り値として型 `Q` の値（`Q` の証明）が得られます。さらにその `Q` の証明を関数 `hqr` に引数として渡した `hqr (hpq hp)` が、求める型 `R` の値（`R` の証明）になります。
- **`and_comm_demo`（`P ∧ Q → Q ∧ P`）**：ペアの証明 `h : P ∧ Q` を受け取り、`h.right : Q` と `h.left : P` を入れ替えて `Q ∧ P` の証明を返す関数です。
- **`or_comm_demo`（`P ∨ Q → Q ∨ P`）**：直和の証明 `h : P ∨ Q` を受け取り、`h` が「`P` の証明から作られたもの（`Or.inl hp`）」なのか「`Q` の証明から作られたもの（`Or.inr hq`）」なのかを `match` で場合分けします。`P` の証明 `hp` が入っていたら `Q ∨ P` の右側（`Or.inr hp`）に、`Q` の証明 `hq` が入っていたら左側（`Or.inl hq`）に入れ直して返すことで、どちらのケースでも `Q ∨ P` の証明を返しています。

`fun hpq hqr hp => ...` に引数の型を書いていませんが、定理の型 `(P → Q) → (Q → R) → (P → R)` から Lean が自動で推論してくれます。Lean 4 Web で `hpq` や `hpq hp` にカーソルを合わせて、それぞれの型がどう見えているかも確かめてみてください。

このように、**「関数の合成」が三段論法の証明**になり、**「ペアの swap」が `∧` の交換律の証明**になり、**「`match` による分岐」が `∨` の交換律の証明**になっています。そして Lean の型チェッカーがエラーを出さなければ、その証明は 100% 正しいことが保証されます！

### 否定 `¬P` を使った証明（対偶）

否定 `¬P` は `P → False` のことでした。これを使うと「対偶」もただの関数合成として証明できます。また、`False.elim` は任意の命題 `C` に対して **`False → C`** という型を持つ組み込みの関数で、「矛盾（`False`）からどんな命題でも導ける」を表します。  
`elim` は **Elimination（除去）** の略です。`False.elim` は値を作るコンストラクタではなく（`False` にはコンストラクタがありませんでした）、手元の `False` の値を「使う」ための関数で、第4章で触れた**爆発律（爆発原理）**そのものです。

```lean play
-- 対偶：(P → Q) → (¬Q → ¬P)
-- 展開すると (P → Q) → (Q → False) → (P → False) なので三段論法と同じ！
theorem contrapositive (P Q : Prop) : (P → Q) → (¬Q → ¬P) :=
  fun hpq hnq hp => hnq (hpq hp)

-- False.elim は「False → 好きな命題」の型を持つ組み込み関数
-- 導きたい命題 C を指定すると、False → C 型の関数になる
#check False.elim (C := 1 = 2)  -- False.elim : False → 1 = 2

-- 矛盾からの導出：P ∧ ¬P → Q
-- h.right : P → False に h.left : P を渡して False を作り、False.elim で Q に変換する
theorem from_contradiction (P Q : Prop) : P ∧ ¬P → Q :=
  fun h => False.elim (h.right h.left)
```

`False.elim (C := 1 = 2)` のように導きたい命題 `C` を指定すると、`False → 1 = 2` という関数になることが確認できます（`from_contradiction` の中では、定理の返り値の型 `Q` から Lean が `C := Q` を自動で補完してくれるため、指定を省略できます）。

## 5.2 ベタ書きがつらくなってくる瞬間

ここまでは1〜4行で書ける短い命題でした。  
では、もう少しだけ複雑な次の命題（分配律）をベタ書きで証明しようとするとどうでしょうか？

```text
P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)
```

完成した証明項自体は次のようになります。

```lean play
theorem and_or_distrib (P Q R : Prop) : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) :=
  fun h =>
    match h.right with
    | Or.inl hq => Or.inl (And.intro h.left hq)
    | Or.inr hr => Or.inr (And.intro h.left hr)
```

完成品を見るとシンプルに見えますが、**これをゼロから自分の頭の中だけで一気に書こうとすると、急に難しくなります**。なぜでしょうか？

- 式の奥深く（たとえば `Or.inl (And.intro ...)` の中）を書いているとき、**「今この位置には何の型が求められているのか？」**を人間が頭の中で追跡し続けなければならない。
- ケースが増えると、**「今このスコープで使える仮定（変数）は何と何だったか？」**を見失いやすい。
- 途中で「この分岐は後で考えるから、とりあえず別の分岐だけ先にチェックしたい」と思っても、式が完成していないとコンパイルが通らない。

## 5.3 穴（`_` / `sorry`）と「型推論の有難み」

ここで、Lean の**型推論**の真価が発揮されます！

証明項をいきなり全部書く代わりに、まだ書けていない部分に **`_`（アンダースコア：穴）** や **`sorry`（仮の穴）** を置いてみましょう。すると Lean の型推論器は、**外側の型と今書いている構造から逆算して、「その穴に埋めるべき型（＝次に証明すべきこと）」と「今使える仮定」を自動で計算して Infoview に教えてくれます**！

下のステップ解説を「次のステップ →」で進めながら、**穴 `_` に型推論が何を教えてくれるか**を観察してみてください。

<InfoviewStep v-bind="step5" />

どうでしょうか？  
**「外枠だけ書いて中に穴を空け、型推論に『残り何の型を作ればいいか』を聞きながら少しずつ穴を埋めていく」**という進め方は、ただの暗算ベタ書きとは比べものにならないほど楽で確実です。

そして実は、**この「穴を空けて型推論にゴールを計算してもらい、1ステップずつ対話的に穴を埋めていく」操作を、さらに書きやすく体系化した仕組み**が、次の第6章で学ぶ **タクティク（tactic）** なのです！

---

<script setup>
const step5 = {
  title: '穴（_）に対する型推論のはたらき',
  fileName: '5_3_steps.lean',
  playgroundCode: `theorem and_or_distrib (P Q R : Prop) : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) :=
  fun h =>
    match h.right with
    | Or.inl hq => Or.inl (And.intro _ _)
    | Or.inr hr => sorry`,
  steps: [
    {
      label: '全体を穴にする',
      code: `theorem and_or_distrib (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) :=
  _`,
      highlightLines: [3],
      stateTitle: 'Lean Infoview（_ にカーソル）',
      tacticState: `don't know how to synthesize placeholder
context:
P Q R : Prop
⊢ P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)`,
      note: '全体を _ にすると、型推論は「ここには P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) 型の項が必要」と教えてくれます。矢印型なので fun h => _ で受け取ればよさそうです。',
    },
    {
      label: '仮定を受け取り分岐する',
      code: `theorem and_or_distrib (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) :=
  fun h =>
    match h.right with
    | Or.inl hq => _
    | Or.inr hr => sorry`,
      highlightLines: [5],
      stateTitle: 'Lean Infoview（5行目の _ にカーソル）',
      tacticState: `don't know how to synthesize placeholder
context:
P Q R : Prop
h : P ∧ (Q ∨ R)
hq : Q
⊢ (P ∧ Q) ∨ (P ∧ R)`,
      note: '右の分岐を sorry で後回しにしつつ、左の分岐に _ を置きました。Infoview を見ると、使える仮定（h と hq）と、ここで作るべき型 (P ∧ Q) ∨ (P ∧ R) が一目瞭然です！',
    },
    {
      label: 'さらに穴を細分化する',
      code: `theorem and_or_distrib (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) :=
  fun h =>
    match h.right with
    | Or.inl hq => Or.inl (And.intro _ _)
    | Or.inr hr => sorry`,
      highlightLines: [5],
      stateTitle: 'Lean Infoview（2つの _ にカーソル）',
      tacticState: `--- 1つ目の _ ---
context: P Q R : Prop, h : P ∧ (Q ∨ R), hq : Q
⊢ P

--- 2つ目の _ ---
context: P Q R : Prop, h : P ∧ (Q ∨ R), hq : Q
⊢ Q`,
      note: 'Or.inl (And.intro _ _) と外枠だけ書くと、型推論が「1つ目の穴は P、2つ目の穴は Q だ」と自動で逆算してくれます！もう人間が頭の中で型を暗算する必要はありません。',
    },
    {
      label: 'すべての穴を埋めて完成',
      code: `theorem and_or_distrib (P Q R : Prop) :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) :=
  fun h =>
    match h.right with
    | Or.inl hq => Or.inl (And.intro h.left hq)
    | Or.inr hr => Or.inr (And.intro h.left hr)`,
      highlightLines: [5, 6],
      stateTitle: 'Lean Infoview',
      tacticState: `No errors / No warnings
（型チェック完了 ＝ 証明完了！）`,
      note: '1つ目の穴に h.left、2つ目の穴に hq、同様に Or.inr 側も埋めれば完了です！',
    },
  ],
}

const ex5_1 = {
  title: '演習 5.1：カリー化の逆（And と → の関係）',
  prompt: 'タクティクを使わず、ベタ書きの証明項で (P ∧ Q → R) → (P → Q → R) を証明してください。',
  starterCode: `theorem curry_prop (P Q R : Prop) : (P ∧ Q → R) → (P → Q → R) :=
  sorry`,
  hint: '引数を3つ受け取る関数 fun h hp hq => ... を書き、hp と hq から And.intro で P ∧ Q を作って h に渡します。',
  solutionCode: `theorem curry_prop (P Q R : Prop) : (P ∧ Q → R) → (P → Q → R) :=
  fun h hp hq => h (And.intro hp hq)`,
  solutionNote: '→ は右結合なので、(P ∧ Q → R) → (P → Q → R) は (P ∧ Q → R) → P → Q → R と同じ意味です（A → B → C → D は A → (B → (C → D)) のこと）。つまり「ペア P ∧ Q を受け取る関数 h」を受け取り、hp と hq を1つずつ受け取って R を返す関数を作ればよいので、fun h hp hq => ... と引数3つの関数として書けます。第1章の演習 1.2（uncurryNat）のちょうど逆方向です！プログラミングの curry 関数とまったく同じコードがそのまま論理の証明になります。',
}

const ex5_2 = {
  title: '演習 5.2：選言の除去（場合分け）',
  prompt: 'タクティクを使わず、(P → R) → (Q → R) → (P ∨ Q → R) を証明してください。途中で _ を置いて Infoview の型推論も確認してみましょう。',
  starterCode: `theorem or_elim_demo (P Q R : Prop) : (P → R) → (Q → R) → (P ∨ Q → R) :=
  sorry`,
  hint: 'fun hpr hqr hpq => match hpq with | Or.inl hp => _ | Or.inr hq => _ と枠を書いて、2つの _ に型推論が何を要求するか確認しましょう。',
  solutionCode: `theorem or_elim_demo (P Q R : Prop) : (P → R) → (Q → R) → (P ∨ Q → R) :=
  fun hpr hqr hpq =>
    match hpq with
    | Or.inl hp => hpr hp
    | Or.inr hq => hqr hq`,
  solutionNote: 'これが選言の除去規則（場合分けによる証明）の正体です。',
}

const ex5_3 = {
  title: '演習 5.3：二重否定の導入',
  prompt: 'タクティクを使わず、P → ¬¬P を証明してください。（ヒント：¬P は P → False のことなので、¬¬P は (P → False) → False です。）',
  starterCode: `theorem double_neg_intro (P : Prop) : P → ¬¬P :=
  sorry`,
  hint: 'P → (P → False) → False の関数を書くのと同じです。fun hp hnp => ... で False を作りましょう。',
  solutionCode: `theorem double_neg_intro (P : Prop) : P → ¬¬P :=
  fun hp hnp => hnp hp`,
  solutionNote: 'ちなみに逆の ¬¬P → P（二重否定の除去）は、構成的論理の枠内だけでは証明項を作れません（古典論理の公理 Classical.em が必要になります）。',
}
</script>

## 章末ハンズオン演習

まずはタクティクを使わず、ベタ書き（必要なら途中に `_` を置いて型推論に助けてもらいながら！）で証明項を完成させてみましょう。

<ExerciseBox v-bind="ex5_1" />

<ExerciseBox v-bind="ex5_2" />

<ExerciseBox v-bind="ex5_3" />

---

## まとめ

- 命題論理の証明は、タクティクなしでも関数やコンストラクタを直接組み立てる「証明項のベタ書き」で書ける。
- 証明が複雑になると、人間が頭の中だけで型と仮定を管理し続けるのは難しい。
- 途中に穴（`_` や `sorry`）を置くと、**型推論が「その穴に必要な型（残りのゴール）」と「使える仮定」を自動で教えてくれる**。

次の [第6章：タクティクによる対話的証明](/chapters/06-tactics) では、この「穴＋型推論」の仕組みをフル活用して対話的に証明を進める **タクティク** を学びます！
