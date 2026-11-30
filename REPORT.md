# klean の最適化一覧

現行のソースを基準に、通常の実行で使われる高速化と、その適用条件を記載する。以前の撤去実験の所要時間は含めない。

## 実行と読み込み

| 最適化 | 適用条件と動作 | 実装 |
| --- | --- | --- |
| 証明検査のプロセス並列化 | 親がNDJSONを一度読み、宣言の順に型と定義を検査する。各定理の証明と直前の環境を保持して、読了後にラウンドロビンで配る。1ワーカーでは親が同じ手順で検査する。 | [klean.kk](src/klean.kk#L20) · [importer.kk](src/importer.kk#L180) |
| 読み込んだ環境の継承 | 複数ワーカーは `fork` で親のヒープを継承する。Linuxでは変更されるまでページを共有し、各ワーカーによる入力の再読み込みと環境の再構築を省く。 | [parallel-inline.c](src/parallel-inline.c#L9) |
| 行バッファとパーサ領域の再利用 | `getline` のバッファを再利用し、yyjsonで行をインプレース解析する。必要な領域が16 KiB以下なら固定プールを使い、大きい行は通常の割り当てを使う。 | [ndjson-inline.c](src/ndjson-inline.c#L7) · [ndjson-inline.c](src/ndjson-inline.c#L74) |
| JSONの重複キー検査 | 12キー以下はスタック上にキーを集めて比較する。より広いオブジェクトはソートして隣接項目を比較する。 | [ndjson-inline.c](src/ndjson-inline.c#L40) |
| 頻出する式の直接デコード | 所定の形の `app`、`lam`、`forallE` を型付きレコードに変換し、汎用JSONオブジェクトの構築を省く。形が合わない行は通常のデコードと検査を通る。 | [ndjson-inline.c](src/ndjson-inline.c#L124) · [importer.kk](src/importer.kk#L285) |
| 名前の再利用 | 同一の親と名前部品からなる名前は、エクスポート内のIDが異なっても同じシンボルに割り当てる。文字列部品と数値部品は区別する。 | [symbols.kk](src/symbols.kk#L3) · [importer.kk](src/importer.kk#L99) |
| 連番IDの密なページ | 式・名前の連続するIDを32項目のページにまとめる。ページのディレクトリを必要に応じて倍増し、連続範囲外のIDには疎表を使う。 | [pool.kk](src/pool.kk#L12) |
| 宣言環境の永続トライ | IDの下位ビットから分岐し、挿入パス以外の枝を共有する。証明が保持する過去の環境を丸ごと複製せずに済む。 | [table.kk](src/table.kk#L3) · [importer.kk](src/importer.kk#L209) |

## NbEと型検査

| 最適化 | 適用条件と動作 | 実装 |
| --- | --- | --- |
| 字句環境の共有と遅延値 | 型検査と評価で同じ字句環境を使う。束縛変数を引数に渡すときは既存の遅延値を使う。宇宙引数のない定数、自然数、`Sort 0` は評価済み値として包む。 | [nbe.kk](src/nbe.kk#L20) · [nbe.kk](src/nbe.kk#L52) · [kernel.kk](src/kernel.kk#L280) |
| ソースIDと自由変数マスク | エクスポートの適用にソースIDと自由変数の位置を持たせ、型の再利用と遅延引数の比較で使う。位置や探索深さがマスクの範囲を超えた場合は未知として扱う。 | [shortcuts.kk](src/shortcuts.kk#L105) · [nbe.kk](src/nbe.kk#L60) |
| 字句スコープ内の型キャッシュ | 同じ字句スコープ内の適用と束縛子で、ソースIDをキーに型を再利用する。 | [shortcuts.kk](src/shortcuts.kk#L44) · [kernel.kk](src/kernel.kk#L291) |
| 開いた適用の型キャッシュ | 宣言ごとの512枠から、同じソースID・束縛深さの候補を探す。参照する自由変数とその型が一致することを上限付きで確認し、不明なら推論し直す。 | [shortcuts.kk](src/shortcuts.kk#L24) · [shortcuts.kk](src/shortcuts.kk#L62) |
| ラムダの検査結果の再利用 | 同じ字句スコープで、同一のソースIDに対して以前検査した期待型との一致を構造比較で確認する。比較が成立しなければ再検査する。 | [shortcuts.kk](src/shortcuts.kk#L384) · [kernel.kk](src/kernel.kk#L258) |
| 適用列をまとめて型推論 | 連続する適用を集め、定数の検査済み関数型を一度にたどる。単相の定数引数の宣言型が要求される型と構造的に一致すれば、その引数の再検査を省く。 | [shortcuts.kk](src/shortcuts.kk#L623) |
| 弱頭正規形の即時判定 | ソート、積、ラムダ、自然数、局所変数などは、そのまま弱頭正規形として返す。 | [shortcuts.kk](src/shortcuts.kk#L244) · [kernel.kk](src/kernel.kk#L84) |
| 命題判定で戻り型を直接読む | 定数が十分に適用され、宣言型の末尾に `Sort` が明示されていれば、その宇宙を確認する。ほかの場合は通常の型計算を使う。 | [shortcuts.kk](src/shortcuts.kk#L291) |
| フィールド型を引数から直接読む | 構造体のフィールド型がコンストラクタのパラメータを直接指し、`Prop` からの射影の特別な検査が不要な場合に適用する。 | [shortcuts.kk](src/shortcuts.kk#L281) · [kernel.kk](src/kernel.kk#L126) |

## 縮約と定義的等価性

| 最適化 | 適用条件と動作 | 実装 |
| --- | --- | --- |
| β縮約で適用列をまとめて処理 | 定義本体や再帰子の右辺に続くラムダに対し、引数をまとめて環境へ入れる。途中のクロージャを生成せずに本体を評価する。 | [shortcuts.kk](src/shortcuts.kk#L129) · [kernel.kk](src/kernel.kk#L21) |
| 射影を定義本体から直接縮約 | 対象の検査済み定義がコンストラクタ適用を露出する形なら、必要なフィールドだけ評価する。 | [shortcuts.kk](src/shortcuts.kk#L254) |
| 構造比較の先行実行 | 1,024ノードを上限に値を構造比較する。遅延適用のソースIDが同じなら、宇宙置換と参照される自由変数を比べ、両辺を評価せずに一致を確認できる場合がある。 | [shortcuts.kk](src/shortcuts.kk#L326) · [shortcuts.kk](src/shortcuts.kk#L379) |
| 適用列の比較と既知の接頭辞 | 適用列をまとめて比較し、構造比較で確認済みの接頭辞は後続の型計算で再検査しない。 | [shortcuts.kk](src/shortcuts.kk#L398) |
| 同一の評価済み引数 | 同じ局所変数、宇宙引数のない同一の定数、同じコンストラクタに属する等しい自然数を、依存型の同定や値の再評価を挟まずに比較する。 | [shortcuts.kk](src/shortcuts.kk#L562) · [kernel.kk](src/kernel.kk#L186) |
| 正準形の束縛子比較 | ラムダ同士または積同士を同じ新しい局所変数で開く。両辺がラムダの場合は、比較が失敗しても同じ本体をη展開で再比較しない。 | [shortcuts.kk](src/shortcuts.kk#L453) · [kernel.kk](src/kernel.kk#L159) |
| 高階の反復比較 | 対象形の高階適用を関数と反復回数で比較する。Church数のような巨大なβ展開を省ける。一致が得られない場合や8,192チェックポイントで打ち切った場合は通常の比較に戻る。 | [shortcuts.kk](src/shortcuts.kk#L467) · [shortcuts.kk](src/shortcuts.kk#L545) |
| 高さ順の展開と有限の試行 | 通常は定義の高さで展開順を決める。4,096チェックポイントで右優先・左優先を各512から試し、全候補が上限に達したら元の計算を再開する。後続の予算は倍増する。 | [strategy.kk](src/strategy.kk#L45) · [strategy.kk](src/strategy.kk#L86) |
| 宇宙レベルの比較 | 構造が一致すれば即座に等しいと判定する。`imax` の条件に必要なときだけ宇宙変数を0と正に分ける。宇宙引数の列は要素ごとに並行走査する。 | [universe.kk](src/universe.kk#L26) · [universe.kk](src/universe.kk#L78) · [shortcuts.kk](src/shortcuts.kk#L314) |

## 自然数とライブラリ依存

| 最適化 | 適用条件と動作 | 実装 |
| --- | --- | --- |
| リテラルと後者列の圧縮 | 自然数を多倍長整数として持つ。開いた加算で生じる `succ` の列は回数と残りの項で持ち、比較では共通の後者をまとめて相殺する。 | [nbe.kk](src/nbe.kk#L9) · [shortcuts.kk](src/shortcuts.kk#L174) · [shortcuts.kk](src/shortcuts.kk#L591) |
| リテラルのコンストラクタキャッシュ | 最初の自然数リテラルで得た `Nat.zero` と `Nat.succ` のIDを、後続のリテラルの取り込みで再利用する。 | [importer.kk](src/importer.kk#L127) · [importer.kk](src/importer.kk#L332) |
| 後者を繰り返す再帰子の直接評価 | 検査済み再帰子の再帰ステップとコンストラクタが所定の形なら、自然数リテラル上の反復をまとめる。条件が異なる再帰子は通常どおり縮約する。 | [shortcuts.kk](src/shortcuts.kk#L142) |
| 予約名で有効になる6演算 | `Nat.div`、`Nat.mod`、`Nat.gcd`、`Nat.land`、`Nat.lor`、`Nat.xor`。名前と型を確認し、宣言本体の意味が組み込み縮約と一致することを前提にする。 | [arithmetic.kk](src/arithmetic.kk#L8) · [importer.kk](src/importer.kk#L214) |
| 定義式を検査する6演算 | `Nat.add`、`Nat.sub`、`Nat.mul`、`Nat.pow`、`Nat.beq`、`Nat.ble`。名前で候補を選び、型と定義式を確認する。 | [arithmetic.kk](src/arithmetic.kk#L25) |
| 多倍長整数での計算 | 認識済みの演算でオペランドを自然数として読める場合に、Kokaの多倍長整数で計算する。大きなべき乗は指数を半分にしながら計算する。 | [shortcuts.kk](src/shortcuts.kk#L166) |

名前で選ぶ専用縮約は上記の `Nat` 算術に限られる。固定ハッシュによる宣言の照合と、`Int`・`List`・`Option`・`Lean.Omega` の専用縮約は現行版から削除済み。文字列リテラルの取り込みと `Quot` の扱いには、Leanの入力形式と規則に従うための固定名がある。

## 適用と測定

- 通常のCLIは `Guided(By-height)` を使う。理論規則とショートカットは `search` エフェクトで分離し、内部テストで `Direct` も使う。任意の探索で上限に達したこと自体は、等価性の結論にしない。 [strategy.kk](src/strategy.kk#L12) · [searchspec.kk](tests/searchspec.kk)
- 製品ビルドはKokaの `-O3` を使う。CコンパイラのCPU固有チューニングとLTOは `CC`・`CFLAGS`・`LDFLAGS` で指定できる。 [Makefile](Makefile#L17)
- Lean 4.36.0 の `Init` 全59,979宣言を `-J 16` で検証した実時間は、3回の中央値で変更前 **11.93秒**、現行版 **12.59秒**。AArch64 LinuxでGCCのネイティブチューニングとLTOを使用した。
