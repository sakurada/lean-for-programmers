# プログラマのためのLean 4入門

強い静的型付け言語の経験があるプログラマに向けて、関数型プログラミングからカリー＝ハワード対応・型推論・タクティク・依存型・構造的帰納法・`rev (rev l) = l` の証明までを **[Lean 4 Web](https://live.lean-lang.org/)** で手を動かしながら学ぶハンズオン Web 教材です。

教材の作成方針は [DESIGN.md](./DESIGN.md) を参照してください。

> **制作について**：この教材（本文・コード例・演習問題・Web サイト構成）は、[DESIGN.md](./DESIGN.md) にまとめた作成方針をもとに **AI によって生成**しています。なお、教材内の Lean 4 コード例および演習解答は、すべてローカルの Lean 4（`lean-examples/`）でコンパイル検証を行っています。

## 特徴

- **ブラウザ完結のハンズオン**：すべてのコード例・章末演習に「▶ Lean 4 Web で開く」ボタンを自動生成。自作の自然数 `MyNat`・リスト `MyList` などの前提定義も自動で付与されるため、ワンクリックでエラーなく実行できます。
- **`.lean` ファイルのダウンロード**：Lean 4 Web が混雑・停止しているときでも、各コードブロックと演習の「⬇ 2_3.lean」ボタンから前提定義込みの単体ファイルを保存し、手元の Lean 4（VS Code など）で試せます。
- **自作型（`MyNat` / `MyList`）で一貫**：標準ライブラリの `Nat`・`List` に頼らず、第2章で自作した型と関数をそのまま第9〜10章の証明編の題材に使います。
- **Infoview ステップ解説**：穴（`_` / `sorry`）に対する型推論の結果や、タクティク1行ごとのゴール遷移をインタラクティブに確認できます。
- **全コードの Lean 4 実機検証**：`lean-examples/` に全章のコードと演習解答を収録し、`lake build` でコンパイル通過を保証しています。

## ローカルでの開発・確認

```bash
# 依存パッケージのインストール
npm install

# 開発サーバー起動（http://localhost:5173）
npm run docs:dev

# 本番ビルド
npm run docs:build

# 教材内 Lean 4 コードの一括検証（elan / lake 導入済み環境）
npm run lean:check
```

## GitHub Pages への公開手順

1. このディレクトリを Git リポジトリとして初期化し、GitHub のリポジトリへ `main` ブランチを push します。
2. GitHub リポジトリの **Settings → Pages → Build and deployment → Source** で **GitHub Actions** を選択します。
3. `.github/workflows/deploy.yml` が自動で走り、数分で公開 URL が発行されます。
