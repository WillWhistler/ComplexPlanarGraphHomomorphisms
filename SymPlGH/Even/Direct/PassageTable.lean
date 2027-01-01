module

public import SymPlGH.Even.Direct.PhysicalCheckerboard
public import SymPlGH.Even.Direct.RecordReadings
public import SymPlGH.Even.Direct.Route.RouteTyping
public import SymPlGH.Even.Direct.IslandShape

/-!
# The replay table: physical coupons, old letters and coupons, and the two passages

Lemmas 14.20 and 14.23. The value of a replay state is read from a table fixed
with the datum (Theorem 14.1). Besides the physical coupons (COPY and the corners `P`, `Q`,
`physicalAlphabet`), the table names the **old letters** (packet letters) and the **old
coupons** (completed coupons, decoders, vacua, tables `C_Σ`, junctions), and it carries the
two **passages** `p_L`, `p_R` of the physical strands through every old letter, given by
their blocks (Theorem 14.1): `pass s ℓ j i a' a` is the entry `(a', a)` of the block
`h_{j i}` of the passage of the strand `s` (`false` for `A_L`, `true` for `A_R`) through
the oriented letter `ℓ`, input colour `i`, output colour `j`.

* `wordBlock`: the block `h^Y_{j i}` of the ordered passage of a whole word (Theorem 14.1): the
  strand enters the word at its left and crosses its letters in order, the intermediate
  colours summed.
* `IsNaturalState`: a state `s : 1 → Y` is natural for a passage when
  `h^Y_{j i} s = [j = i] s` for all colours, that is `p_Y (e_i ⊗ s) = s ⊗ e_i`.
* `ReplayTable`: the table with the magic laws of the blocks (orthogonal projections, rows
  and columns resolutions of the identity, Theorem 14.1) and the naturality of every old
  coupon for both passages (Lemma 14.23: owners are natural for both physical passages).
* `Expr.addresses`: the word addresses a recipe reads (with `Expr.labels`, its coupons).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The word addresses a recipe reads. -/
def Expr.addresses : Expr → List ℕ
  | .coupon _ s t => [s,t]
  | .identity w => [w]
  | .cup w => [w]
  | .cap w => [w]
  | .comp f g => f.addresses ++ g.addresses
  | .tensor f g => f.addresses ++ g.addresses

section Blocks

variable {K : Type} [CommRing K]

/-- The blocks of a passage of a strand through the old letters: `h letter j i a' a` is the
entry `(a', a)` of the block `h_{j i}` (input colour `i`, output colour `j`). -/
abbrev Blocks (K : Type) := Letter → ℕ → ℕ → ℕ → ℕ → K

/-- **The block of a whole word** (Theorem 14.1): `h^{x Y}_{j i} = Σ_k h^x_{k i} ⊗ h^Y_{j k}`,
the strand (of `n` colours) entering at the left; `h^{[]}_{j i} = [j = i]`. Index lists of
the wrong length give zero. -/
def wordBlock (n : ℕ) (h : Blocks K) : Word → ℕ → ℕ → List ℕ → List ℕ → K
  | [], j, i, [], [] => if j = i then 1 else 0
  | x :: w, j, i, a' :: y', a :: y => ∑ k : Fin n, h x k.val i a' a * wordBlock n h w j k.val y' y
  | _, _, _, _, _ => 0

/-- **A natural state** (for Lemma 14.20): the state `t` of the word `W` satisfies
`h^W_{j i} t = [j = i] t` for every pair of colours, i.e. `p_W (e_i ⊗ t) = t ⊗ e_i`. -/
def IsNaturalState (dim : ℕ → ℕ) (n : ℕ) (h : Blocks K) (W : Word) (t : List ℕ → K) : Prop :=
  ∀ i j, i < n → j < n → ∀ y', Valid dim W y' →
    sumOver dim W (fun y => wordBlock n h W j i y' y * t y) = if j = i then t y' else 0

/-- **A natural open map** `f : X → Y`: `h^Y_{j i} f = f h^X_{j i}` for every pair of
colours. -/
def IsNaturalMap (dim : ℕ → ℕ) (n : ℕ) (h : Blocks K) (X Y : Word) (f : List ℕ → List ℕ → K) : Prop :=
  ∀ i j, i < n → j < n → ∀ y' x, Valid dim Y y' → Valid dim X x →
    sumOver dim Y (fun y => wordBlock n h Y j i y' y * f y x) =
      sumOver dim X (fun x' => f y' x' * wordBlock n h X j i x' x)

variable {n : ℕ} {h : Blocks K} in
/-- **Naturality reads only the values on valid colourings.** -/
theorem IsNaturalMap.congr_valid {dim : ℕ → ℕ} {X Y : Word} {f g : List ℕ → List ℕ → K}
    (e : ∀ y x, Valid dim Y y → Valid dim X x → f y x = g y x) (nat : IsNaturalMap dim n h X Y f) :
    IsNaturalMap dim n h X Y g := by
  intro i j hi hj y' x vy' vx
  rw [sumOver_congr dim Y (fun y vy => by rw [← e y x vy vx]),
    sumOver_congr dim X (fun x' vx' => by rw [← e y' x' vy' vx'])]
  exact nat i j hi hj y' x vy' vx

/-- **A magic array of blocks** on the listed letters (Theorem 14.1): every block is an
orthogonal projection, the blocks of one column and the blocks of one row are orthogonal,
and every row and every column is a resolution of the identity. -/
structure MagicBlocks [StarRing K] (dim : ℕ → ℕ) (letters : List ℕ) (n : ℕ) (h : Blocks K) : Prop where
  idempotent : ∀ x : Letter, x.1 ∈ letters → ∀ j i, j < n → i < n → ∀ a b, a < dim x.1 → b < dim x.1 →
    ∑ c : Fin (dim x.1), h x j i a c * h x j i c b = h x j i a b
  selfAdjoint : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, star (h x j i a b) = h x j i b a
  orthogonal : ∀ x : Letter, x.1 ∈ letters → ∀ j k i, j < n → k < n → i < n → j ≠ k → ∀ a b,
    a < dim x.1 → b < dim x.1 → ∑ c : Fin (dim x.1), h x j i a c * h x k i c b = 0
  rowOrthogonal : ∀ x : Letter, x.1 ∈ letters → ∀ j i k, j < n → i < n → k < n → ∀ a b,
    a < dim x.1 → b < dim x.1 → ∑ c : Fin (dim x.1), h x j i a c * h x j k c b = if i = k then h x j i a b else 0
  column : ∀ x : Letter, x.1 ∈ letters → ∀ i, i < n → ∀ a b, a < dim x.1 → b < dim x.1 →
    ∑ j : Fin n, h x j.val i a b = if a = b then 1 else 0
  row : ∀ x : Letter, x.1 ∈ letters → ∀ j, j < n → ∀ a b, a < dim x.1 → b < dim x.1 →
    ∑ i : Fin n, h x j i.val a b = if a = b then 1 else 0

end Blocks

/-- The source path of an oriented letter: the first and last source of the letter, reversed
for the dual (Section 14). -/
def letterPathOf (letterPath : ℕ → ℕ × ℕ) (a : Letter) : ℕ × ℕ :=
  if a.2 then (letterPath a.1).swap else letterPath a.1

/-- The source paths of the letters of a word chain from the source `src` back to the source `1`
(the word is based at one when `src = 1`, Lemma 14.21). -/
def PathChain (letterPath : ℕ → ℕ × ℕ) : ℕ → Word → Prop
  | src, [] => src = 1
  | src, a :: w => (letterPathOf letterPath a).1 = src ∧ PathChain letterPath (letterPathOf letterPath a).2 w

/-- The coefficient of the crossing `s_1 : A_R ⊗ A_L → A_L ⊗
A_R` of the two shores (Lemma 14.13): input `y` in `A_R`, `x` in `A_L`; output `f` in `A_L`, `c` in `A_R`; `s_1(f, c; y,
x) = q⁻¹ H_{x c} conj(H_{f c}) conj(H_{x y}) H_{f y}`. -/
def crossingEntry {K : Type} [Field K] [StarRing K] {q : ℕ} (H : Matrix (Fin q) (Fin q) K) (f c y x : ℕ) : K :=
  (q : K)⁻¹ * natEntry H x c * star (natEntry H f c) * star (natEntry H x y) * natEntry H f y

/-- **The entry of a host passage** (Section 14) read on the ports `[hostIn, hostOut, yOut, segOut, segIn, yIn]`
of a host passage node, as the strip is read (`ReplayTable.stripEntry`): the old wire enters at the flagged port
`yOut` and leaves at `yIn`. The host ribbon `a` into the passage, the host ribbon `b` out of it, the input
assignment `s` of the word `Y` (on the dual port `yOut`, reversed), the last ribbon `b'` and the first ribbon `a'` of
the segment, the output assignment `t` on `yIn`; the entry is `Γ^Y_{t s}(E_{a' b'})_{a b}` for the host passage
`hb`. -/
def hostPassEntryOf {K : Type} [CommRing K] (q : ℕ)
    (hb : Word → List ℕ → List ℕ → Matrix (Fin q) (Fin q) K →ₗ[K] Matrix (Fin q) (Fin q) K) (V : Word) :
    List ℕ → K
  | a :: b :: rest =>
      let m := (V.length - 4) / 2
      let Y := V.drop (m + 4)
      let b' := (rest.drop m).headD 0
      let a' := (rest.drop (m + 1)).headD 0
      if h : a < q ∧ b < q ∧ a' < q ∧ b' < q then
        hb Y (rest.drop (m + 2)) (rest.take m).reverse (Matrix.single ⟨a',h.2.2.1⟩ ⟨b',h.2.2.2⟩ 1) ⟨a,h.1⟩ ⟨b,h.2.1⟩
      else 0
  | _ => 0

/-- **The replay table** (Lemmas 14.24, 14.32 and 14.37): the physical
coupons of the checkerboard over a Hadamard matrix `H` of order `q`, the old table `old`, the
lists of old letters and old coupon labels, the passages of the two strands (`pass false` of
`A_L`, `pass true` of `A_R`) and of the reader codes (`codePass c`, of `codeSize c` colours)
through the old letters, with the magic laws (Lemma 14.24) and the naturality of the
old coupons for the passages of both strands (Section 14). -/
structure ReplayTable (K : Type) [Field K] [StarRing K] where
  q : ℕ
  L : PhysicalLabels
  distinct : L.Distinct
  H : Matrix (Fin q) (Fin q) K
  hadamard : H.IsHadamard
  /-- The order of the Hadamard matrix is invertible in the field (characteristic zero). -/
  q_nonzero : (q : K) ≠ 0
  old : Alphabet K
  oldLetters : List ℕ
  oldLabels : List ℕ
  pass : Bool → Blocks K
  /-- The reader codes of the old letters (Section 13) and their passages. -/
  codes : ℕ
  reader : ℕ → Fin (codes+1)
  codeSize : ℕ → ℕ
  codePass : ℕ → Blocks K
  /-- The vacua of the two banks (Lemmas 14.20, 14.22 and 14.23): `vacua false` on `A_L`, `vacua true` on `A_R`. -/
  vacua : Bool → List ℕ
  /-- The bounded local maps of the record (Lemma 14.34), each with its completion. -/
  localLabels : List ℕ
  completion : ℕ → ℕ
  vacuaOld : ∀ s, ∀ l ∈ vacua s, l ∈ oldLabels
  localOld : ∀ l ∈ localLabels, l ∈ oldLabels
  completionOld : ∀ l ∈ localLabels, completion l ∈ oldLabels
  /-- The physical letters are not old letters. -/
  physicalLetters : L.strandL ∉ oldLetters ∧ L.strandR ∉ oldLetters ∧ L.host ∉ oldLetters
  /-- The physical coupons are not old coupons. -/
  physicalLabels : L.copy ∉ oldLabels ∧ L.cornerP ∉ oldLabels ∧ L.cornerQ ∉ oldLabels
  /-- The strip coupons: the passage of the strand `A_L` (`strip false`) or `A_R`
  (`strip true`) through an old word on a root edge (Section 14). -/
  strip : Bool → ℕ
  stripDistinct : strip false ≠ strip true ∧ ∀ s, strip s ≠ L.copy ∧ strip s ≠ L.cornerP ∧ strip s ≠ L.cornerQ ∧
    strip s ∉ oldLabels
  /-- The decoders of the two shores (Lemmas 14.13 and 14.20): `decoders false` with output strand
  `A_L`, `decoders true` with output `A_R`; a decoder reads its old input word, then its
  physical leg. -/
  decoders : Bool → List ℕ
  decodersApart : ∀ s, ∀ l ∈ decoders s, l ∉ oldLabels ∧ l ≠ L.copy ∧ l ≠ L.cornerP ∧ l ≠ L.cornerQ ∧
    l ≠ strip false ∧ l ≠ strip true
  /-- The transport label (Section 14): the transport `β_{X,M}` of a current `M` through an old word `X`, read at
  every word on the type `X ++ [(M, false)] ++ [(N, true)] ++ dualWord X`; no old label, no physical label, no
  strip and no decoder. -/
  transportLabel : ℕ
  transportApart : transportLabel ∉ oldLabels ∧ transportLabel ≠ L.copy ∧ transportLabel ≠ L.cornerP ∧
    transportLabel ≠ L.cornerQ ∧ ∀ s, transportLabel ≠ strip s ∧ transportLabel ∉ decoders s
  /-- The charts of the currents of the vacua of the shore `s` (Lemmas 14.20 and 14.22): the inclusion `j_M` and its
  unnormalised form, read on `[(N, false), (A_s, true), (A_s, false)]`; no old label, no physical label, no strip,
  no decoder, not the transport. -/
  charts : Bool → List ℕ
  chartsApart : ∀ s, ∀ l ∈ charts s, l ∉ oldLabels ∧ l ≠ L.copy ∧ l ≠ L.cornerP ∧ l ≠ L.cornerQ ∧
    (∀ s', l ≠ strip s' ∧ l ∉ decoders s') ∧ l ≠ transportLabel
  /-- The passages of the two strands are magic arrays of `q` colours. -/
  magic : ∀ s, MagicBlocks old.dim oldLetters q (pass s)
  /-- The passages of the codes are magic arrays. -/
  codeMagic : ∀ c ≤ codes, MagicBlocks old.dim oldLetters (codeSize c) (codePass c)
  /-- **The mates of the dual letters** (Section 14): the block of the passage of a strand through the dual of an old
  letter is the block through the letter with the colours and the letter indices exchanged. -/
  mate : ∀ s, ∀ x : Letter, x.1 ∈ oldLetters → ∀ j i a b, pass s (x.1,!x.2) j i a b = pass s x i j b a
  /-- The mates of the dual letters for the passages of the codes (Lemma 14.24). -/
  codeMate : ∀ c ≤ codes, ∀ x : Letter, x.1 ∈ oldLetters → ∀ j i a b,
    codePass c (x.1,!x.2) j i a b = codePass c x i j b a
  /-- Every old coupon other than a bounded local map or a vacuum, read as a state of a word of
  old letters, is natural for the passages of both strands (Section 14). An old coupon is an
  occurrence and carries its own list variable (Lemma 14.34); no naturality for the code passages is asked. -/
  couponNatural : ∀ l ∈ oldLabels, l ∉ localLabels → (∀ s, l ∉ vacua s) → ∀ W : Word, (∀ a ∈ W, a.1 ∈ oldLetters) →
    ∀ s, IsNaturalState old.dim q (pass s) W (fun y => old.coupon l [] W y [])
  /-- **The opposite transparency of a vacuum** (Lemma 14.22): the vacuum of a current of the bank
  of the shore `s`, read as a state of a word of old letters, is natural for the passage of the
  other strand. -/
  vacuumNatural : ∀ s, ∀ l ∈ vacua s, ∀ W : Word, (∀ a ∈ W, a.1 ∈ oldLetters) →
    IsNaturalState old.dim q (pass (!s)) W (fun y => old.coupon l [] W y [])
  /-- **The host passage of an old word** (Lemma 14.13): for every old word `W` based at
  the source one (`PathChain letterPath 1 W`, Lemma 14.21) and assignments `t` (output) and `s` (input)
  of `W`, the block `Γ^W_{t s}` is a linear map of the host algebra. -/
  hostBlock : Word → List ℕ → List ℕ → Matrix (Fin q) (Fin q) K →ₗ[K] Matrix (Fin q) (Fin q) K
  /-- The source path of every letter (first and last source, Lemma 14.21). -/
  letterPath : ℕ → ℕ × ℕ
  /-- The host passage fixes the unit: `Γ^W_{t s}(1) = [t = s]`. -/
  hostUnit : ∀ W : Word, (∀ a ∈ W, a.1 ∈ oldLetters) → PathChain letterPath 1 W → ∀ t s, Valid old.dim W t →
    Valid old.dim W s →
    hostBlock W t s 1 = if t = s then 1 else 0
  /-- **Naturality of the host passage for the host product** (Lemma 14.7):
  `Γ^W_{t s}(M N) = Σ_m Γ^W_{t m}(M) Γ^W_{m s}(N)`, the old word crossing the two factors in order. -/
  hostProduct : ∀ W : Word, (∀ a ∈ W, a.1 ∈ oldLetters) → PathChain letterPath 1 W → ∀ t s, Valid old.dim W t →
    Valid old.dim W s →
    ∀ M N, hostBlock W t s (M * N) = sumOver old.dim W (fun m => hostBlock W t m M * hostBlock W m s N)
  /-- **The host passage reads the regular corners of the shore L** (Lemma 14.13,
  `h (j_L ⊗ I_X) = (I_X ⊗ j_L) p_L`): `Γ^W_{t s}(P_x) = Σ_z h^W_{z x}(t, s) P_z` for the passage of
  `A_L`. -/
  hostReadsP : ∀ W : Word, (∀ a ∈ W, a.1 ∈ oldLetters) → PathChain letterPath 1 W → ∀ t s, Valid old.dim W t →
    Valid old.dim W s →
    ∀ x : Fin q, hostBlock W t s (SymPlGH.CopyPartition.checkerboardRowProjection x) =
      ∑ z : Fin q, wordBlock q (pass false) W z.val x.val t s • SymPlGH.CopyPartition.checkerboardRowProjection z
  /-- The mirror for the shore R: `Γ^W_{t s}(Q_y) = Σ_w h^W_{w y}(t, s) Q_w` for the passage of
  `A_R`. -/
  hostReadsQ : ∀ W : Word, (∀ a ∈ W, a.1 ∈ oldLetters) → PathChain letterPath 1 W → ∀ t s, Valid old.dim W t →
    Valid old.dim W s →
    ∀ y : Fin q, hostBlock W t s (SymPlGH.CopyPartition.checkerboardColumnProjection H y) =
      ∑ w : Fin q, wordBlock q (pass true) W w.val y.val t s • SymPlGH.CopyPartition.checkerboardColumnProjection H w
  /-- **The host passage coupon** (Section 14): the passage of an old word on the host edge above a segment
  of a host cycle, a node with the ports `[hostIn, hostOut, yOut, segOut, segIn, yIn]`; no old label, no physical
  label, no strip, no decoder, not the transport label, not a chart. -/
  hostPass : ℕ
  hostPassApart : hostPass ∉ oldLabels ∧ hostPass ≠ L.copy ∧ hostPass ≠ L.cornerP ∧ hostPass ≠ L.cornerQ ∧
    hostPass ≠ transportLabel ∧ (∀ s, hostPass ≠ strip s ∧ hostPass ∉ decoders s ∧ hostPass ∉ charts s)
  /-- The entry of the host passage coupon is the host passage `Γ^Y_{t s}(E_{a' b'})_{a b}`. -/
  hostPassCoupon : ∀ V o, old.coupon hostPass [] V o [] = hostPassEntryOf q hostBlock V o
  /-- **The own root square of a decoder** (Lemmas 14.7 and 14.20), in the state form: the decoder `l` is the bend of a
  map `k: Z^v → A_s`, its columns are matched for the passage of the strand of its own shore,
  `Σ_z' h^Z_(i j)(z, z') k(z' ++ [j]) = [i = j] k(z ++ [j])`. -/
  ownSquare : ∀ s, ∀ l ∈ decoders s, ∀ Z : Word, (∀ a ∈ Z, a.1 ∈ oldLetters) → ∀ i j, i < q → j < q →
    ∀ z, Valid old.dim Z z →
      sumOver old.dim Z (fun z' => wordBlock q (pass s) Z i j z z' *
        old.coupon l [] (Z ++ [((if s then L.strandR else L.strandL),false)]) (z' ++ [j]) []) =
      if i = j then old.coupon l [] (Z ++ [((if s then L.strandR else L.strandL),false)]) (z ++ [j]) [] else 0
  /-- **The opposite square of a decoder of `A_R`** (Lemmas 14.7 and 14.20), in the state form: the inverse crossing
  of the shores against the passage of `A_L`,
  `Σ_x conj s_1(y, x; f, c) l(w ++ [x]) = Σ_w' h^W_(y c)(w, w') l(w' ++ [f])`. -/
  oppositeSquareR : ∀ l ∈ decoders true, ∀ W : Word, (∀ a ∈ W, a.1 ∈ oldLetters) → ∀ y f c, y < q → f < q →
    c < q → ∀ w, Valid old.dim W w →
      ∑ x : Fin q, star (crossingEntry H y x.val f c) * old.coupon l [] (W ++ [(L.strandR,false)]) (w ++ [x.val]) [] =
        sumOver old.dim W (fun w' => wordBlock q (pass false) W y c w w' *
          old.coupon l [] (W ++ [(L.strandR,false)]) (w' ++ [f]) [])
  /-- **The opposite square of a decoder of `A_L`** (the mirror, Lemmas 14.7 and 14.20), in the state form:
  `Σ_x s_1(f, c; y, x) k(z ++ [x]) = Σ_z' h^Z_(y c)(z, z') k(z' ++ [f])` for the passage of `A_R`. -/
  oppositeSquareL : ∀ l ∈ decoders false, ∀ Z : Word, (∀ a ∈ Z, a.1 ∈ oldLetters) → ∀ y f c, y < q → f < q →
    c < q → ∀ z, Valid old.dim Z z →
      ∑ x : Fin q, crossingEntry H f c y x.val * old.coupon l [] (Z ++ [(L.strandL,false)]) (z ++ [x.val]) [] =
        sumOver old.dim Z (fun z' => wordBlock q (pass true) Z y c z z' *
          old.coupon l [] (Z ++ [(L.strandL,false)]) (z' ++ [f]) [])
  /-- **The coupon labels of the island owners** (Lemma 14.37), for the strand letter `a` of a shore: the unit and
  the split of the enlarged COPY, the enlarged strip, the enlarged leaf, and the closure of each chart `ch`. They read
  no word: the words of a coupon are read off its type. -/
  islandUnit : ℕ → ℕ
  islandDup : ℕ → ℕ
  islandStrip : ℕ → ℕ
  islandLeaf : ℕ → ℕ
  islandClose : ℕ → ℕ → ℕ
  /-- No island label is an old label, a physical label, a strip, a decoder, a chart, the transport or the host
  passage. -/
  islandApart : ∀ a ch, ∀ l ∈ [islandUnit a, islandDup a, islandStrip a, islandLeaf a, islandClose a ch],
    l ∉ oldLabels ∧ l ≠ L.copy ∧ l ≠ L.cornerP ∧ l ≠ L.cornerQ ∧ l ≠ transportLabel ∧ l ≠ hostPass ∧
      ∀ s, l ≠ strip s ∧ l ∉ decoders s ∧ l ∉ charts s
  /-- **The unit of the enlarged COPY** (Lemma 14.37): the two rails pass and the strand starts on the leg. -/
  islandUnitEntry : ∀ (s : Bool) (z x z' c x' : ℕ),
    old.coupon (islandUnit (if s then L.strandR else L.strandL))
        [((if s then L.strandR else L.strandL),true),((if s then L.strandR else L.strandL),false)]
        (enlargedLegWord (if s then L.strandR else L.strandL)) [z',c,x'] [z,x] =
      if z' = z ∧ x' = x then 1 else 0
  /-- **The split of an enlarged leg** (Lemma 14.37, a node with two child ports): the left rail passes to the first leg
  and the right rail to the second, a coevaluation joins the two legs, and COPY duplicates the strand of the leg. -/
  islandDupEntry : ∀ (s : Bool) (z c x z₁ c₁ x₁ z₂ c₂ x₂ : ℕ),
    old.coupon (islandDup (if s then L.strandR else L.strandL)) (enlargedLegWord (if s then L.strandR else L.strandL))
        (enlargedLegWord (if s then L.strandR else L.strandL) ++ enlargedLegWord (if s then L.strandR else L.strandL))
        [z₁,c₁,x₁,z₂,c₂,x₂] [z,c,x] =
      (if z₁ = z ∧ x₁ = z₂ ∧ x₂ = x then 1 else 0) * (if AllEqual [c,c₁,c₂] then 1 else 0)
  /-- **The enlarged strip** on the word `Y` (Lemma 14.37): the strip of the chain, the left rail passing
  through `Y` from `z` to `z'` and the right rail through `Yᵛ` from `x'` to `x`. -/
  islandStripEntry : ∀ (s : Bool) (Y : Word) (z c x z' c' x' : ℕ) (yo yo' : List ℕ), z < q → c < q → x < q →
    z' < q → c' < q → x' < q → Valid (physicalAlphabet L H old).dim Y yo →
    Valid (physicalAlphabet L H old).dim (WordNode.dualWord Y) yo' →
    old.coupon (islandStrip (if s then L.strandR else L.strandL)) (enlargedLegWord (if s then L.strandR else L.strandL))
        (Y ++ (enlargedLegWord (if s then L.strandR else L.strandL) ++ WordNode.dualWord Y))
        (yo ++ ([z',c',x'] ++ yo')) [z,c,x] =
      sumOver (physicalAlphabet L H old).dim Y (fun yi => sumOver (physicalAlphabet L H old).dim
        (WordNode.dualWord Y) (fun yi' => wordBlock q (pass s) Y z' z yo yi *
          wordBlock q (pass s) Y c' c yi yi'.reverse * wordBlock q (pass s) (WordNode.dualWord Y) x x' yo' yi'))
  /-- **The enlarged leaf** on the input word `Z` of a decoder (Lemma 14.37): the passage of the rail through `Z`, from
  `z` to `x`, closed by the evaluation. -/
  islandLeafEntry : ∀ (s : Bool) (Z : Word) (z x : ℕ) (r w : List ℕ), z < q → x < q →
    Valid (physicalAlphabet L H old).dim Z r → Valid (physicalAlphabet L H old).dim Z w →
    old.coupon (islandLeaf (if s then L.strandR else L.strandL))
        ([((if s then L.strandR else L.strandL),true)] ++ (Z ++ [((if s then L.strandR else L.strandL),false)])) Z r
        ([z] ++ (w ++ [x])) =
      wordBlock q (pass s) Z x z r w
  /-- **The closure of a chart** of the shore (Lemma 14.37): the chart, its letter bent to the input `Nᵛ`. -/
  islandCloseEntry : ∀ (s : Bool) (N : ℕ), ∀ ch ∈ charts s, ∀ (tt z x : ℕ),
    old.coupon (islandClose (if s then L.strandR else L.strandL) ch) [(N,true)]
        [((if s then L.strandR else L.strandL),true),((if s then L.strandR else L.strandL),false)] [z,x] [tt] =
      old.coupon ch [] [(N,false),((if s then L.strandR else L.strandL),true),
        ((if s then L.strandR else L.strandL),false)] [tt,z,x] []
  /-- The typing data of the route (Lemmas 14.7 and 14.34): the list-`1` labels (the strips, COPY and the
  transport label), the listed types of the other labels (an old label at its own type, a corner or a decoder at
  its listed types), the labels beyond the old ones, the transport label with the transported currents, the rail
  letters and the shape of the strips. Every replay state has its coupons at these types (`Shape.typed`). -/
  typing : RouteTyping

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The entry of a strip coupon with ports `[leg in, Y in, leg out, Y out]` (the cyclic order of a
crossing of the leg by the old wire), read as a state on its port word: every port is an output, and the
port `Y out`, read flagged (the dual word, reversed indices), is the genuine bend of an input. The strip is
the planar bend of the passage `p : A ⊗ Y → Y ⊗ A` with the input arc `[Y out, leg in]` bent: the strand
enters at `leg in`, the wire enters at `Y out` and leaves at `Y in`. The entry is the block `h^Y_{j i}`
(Theorem 14.1: `p(e_i ⊗ ξ) = Σ_j h_{j i} ξ ⊗ e_j`), input colour `i` on the leg in, output colour `j` on the
leg out, output index on `Y in` and input index on `Y out` (Section 14). -/
def stripEntry {K : Type} [CommRing K] (n : ℕ) (h : Blocks K) (W : Word) (idx : List ℕ) : K :=
  let m := (W.length - 2) / 2
  let Y := (W.drop 1).take m
  match idx with
  | i :: rest => wordBlock n h Y ((rest.drop m).headD 0) i (rest.take m) (rest.drop (m + 1)).reverse
  | [] => 0

/-- The coupon table of the replay: the strip coupons of the two strands, then
`physicalAlphabet` (COPY, the corners, the old table). -/
def alphabet : Alphabet K where
  dim := (physicalAlphabet T.L T.H T.old).dim
  coupon label U V o i :=
    if label = T.strip false then stripEntry T.q (T.pass false) V o
    else if label = T.strip true then stripEntry T.q (T.pass true) V o
    else (physicalAlphabet T.L T.H T.old).coupon label U V o i

/-- The coupons of the alphabet are those of the physical alphabet. -/
theorem alphabet_coupon_physical {label : ℕ} (notL : label ≠ T.strip false) (notR : label ≠ T.strip true) :
    T.alphabet.coupon label = (physicalAlphabet T.L T.H T.old).coupon label := by
  funext U V o i
  simp [alphabet,notL,notR]

/-- The COPY coupon of the table has the entry `1` exactly when all legs carry one colour (Theorem 14.1). -/
theorem alphabet_coupon_copy (U V : Word) (o i : List ℕ) :
    T.alphabet.coupon T.L.copy U V o i = if AllEqual o then 1 else 0 := by
  rw [alphabet_coupon_physical T (T.stripDistinct.2 false).1.symm (T.stripDistinct.2 true).1.symm]
  simp [physicalAlphabet]

/-- The physical table of the corners with `Tr(P_x Q_y) = q⁻¹` (Lemma 14.4). -/
def physical : PhysicalTable T.alphabet T.L (T.q : K)⁻¹ :=
  let base := PhysicalTable.ofHadamard T.L T.distinct T.H T.hadamard T.old
  have copyL := alphabet_coupon_physical T (T.stripDistinct.2 false).1.symm (T.stripDistinct.2 true).1.symm
  have cornerP := alphabet_coupon_physical T (T.stripDistinct.2 false).2.1.symm (T.stripDistinct.2 true).2.1.symm
  have cornerQ := alphabet_coupon_physical T (T.stripDistinct.2 false).2.2.1.symm (T.stripDistinct.2 true).2.2.1.symm
  { v := base.v, w := base.w, s := base.s, t := base.t
    copy := fun W l => by rw [copyL]; exact base.copy W l
    cornerP := fun W i a b => by rw [cornerP]; exact base.cornerP W i a b
    cornerQ := fun W j a b => by rw [cornerQ]; exact base.cornerQ W j a b
    trace := fun i j hi hj => base.trace i j hi hj }

end ReplayTable

/-- The state a node of a drawing denotes on the concatenation of its port words: the coupon
entry, or the recipe read as a state. -/
def nodeState {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram) (word : ℕ → Word) (v : MacroVertex) :
    List ℕ → K :=
  match v.1 with
  | .inl label => fun y => A.coupon label [] (v.2.flatMap (portWord word)) y []
  | .inr recipe => fun y => recipe.eval A ws y []

/-- The island labels of the shore `s` (Lemma 14.37): the unit, the split, the strip and the leaf of its strand, and
the closures of its charts. -/
def ReplayTable.islandLabels {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Bool) : List ℕ :=
  [T.islandUnit (if s then T.L.strandR else T.L.strandL),T.islandDup (if s then T.L.strandR else T.L.strandL),
    T.islandStrip (if s then T.L.strandR else T.L.strandL),T.islandLeaf (if s then T.L.strandR else T.L.strandL)] ++
    (T.charts s).map (T.islandClose (if s then T.L.strandR else T.L.strandL))

/-- The labels a recipe of the record may read (Lemmas 14.7, 14.22, 14.34, 14.36 and 14.37): the old coupons, the
decoders of both shores, COPY, the two corners, the two strips (the physical tree of an island recipe), the transport,
the charts of both shores, and the island labels of both shores (the enlarged recipe of an island owner). -/
def ReplayTable.recordLabels {K : Type} [Field K] [StarRing K] (T : ReplayTable K) : List ℕ :=
  T.oldLabels ++ T.decoders false ++ T.decoders true ++
    [T.L.copy,T.L.cornerP,T.L.cornerQ,T.strip false,T.strip true,T.transportLabel] ++ T.charts false ++ T.charts true ++
    T.islandLabels false ++ T.islandLabels true

/-- An old coupon is a label of the record. -/
theorem ReplayTable.mem_recordLabels_of_old {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {l : ℕ}
    (h : l ∈ T.oldLabels) : l ∈ T.recordLabels := by
  simp [ReplayTable.recordLabels, h]

/-- **A letter of the record** (for Lemma 14.34): an old letter or the letter of a strand. -/
def ReplayTable.RecordLetter {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (x : ℕ) : Prop :=
  x ∈ T.oldLetters ∨ x = T.L.strandL ∨ x = T.L.strandR

/-- A node of a drawing **is a node of the record** (for Lemma 14.34): an old coupon of the
table, or an owner whose recipe reads labels of the record and words of old letters and of the
letters of the strands (an island recipe expands into its physical tree, Lemmas 14.34, 14.36 and 14.37; no owner reads
the host). -/
def ReplayTable.RecordNode {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (v : MacroVertex) :
    Prop :=
  (∃ l ∈ T.oldLabels, v.1 = .inl l) ∨
    ∃ recipe, v.1 = .inr recipe ∧ (∀ l ∈ recipe.labels, l ∈ T.recordLabels) ∧
      ∀ w ∈ recipe.addresses, ∀ a ∈ m.1.word w, T.RecordLetter a.1

/-- The passages of the table: the two strands and the reader codes, each with its number of
colours. -/
def ReplayTable.Passage {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (n : ℕ) (h : Blocks K) : Prop :=
  (∃ s, n = T.q ∧ h = T.pass s) ∨ ∃ c ≤ T.codes, n = T.codeSize c ∧ h = T.codePass c

/-- A node of a drawing **is natural for both strands** (for Lemma 14.34): the state it denotes on its port
word commutes with the passages of `A_L` and `A_R`. -/
def ReplayTable.NaturalNode {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (v : MacroVertex) :
    Prop :=
  ∀ s, IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord m)))
    (nodeState T.alphabet m.1 (macroWord m) v)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (ws : WordProgram)

/-- A vacuum factor of an owner (Section 14): the vacuum coupon of a bank of the shore `s`, or
the empty type. -/
def VacuumFactor (s : Bool) (e : Expr) : Prop :=
  (∃ w, e = .identity w ∧ ws.word w = []) ∨ ∃ l ∈ T.vacua s, ∃ x y, e = .coupon l x y

/-- **The owner normal form** (for Lemma 14.13): an owner node is `J (ω_B ⊗ ω_A)`, `ω_B` a vacuum of
`Bank_R` or empty, `ω_A` a vacuum of `Bank_L` or empty, with `J` natural for both strands (Lemma 14.20). -/
def OwnerNormalForm (recipe : Expr) : Prop :=
  ∃ vb va J, recipe = .comp (.tensor vb va) J ∧ T.VacuumFactor ws true vb ∧ T.VacuumFactor ws false va ∧
    ∀ s, IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src ws) (J.tgt ws) (J.eval T.alphabet ws)

/-- A node that is a bounded local map of the record (for Lemma 14.34). -/
def LocalNode (v : MacroVertex) : Prop := ∃ l ∈ T.localLabels, v.1 = .inl l

/-- An island coefficient (for Lemma 14.34): a recipe reading labels of the record and
words of old letters and of the physical letters only. -/
def IslandRecipe (recipe : Expr) : Prop :=
  (∀ l ∈ recipe.labels, l ∈ T.recordLabels) ∧
    ∀ w ∈ recipe.addresses, ∀ a ∈ ws.word w,
      a.1 ∈ T.oldLetters ∨ a.1 = T.L.strandL ∨ a.1 = T.L.strandR ∨ a.1 = T.L.host

end ReplayTable

end SymPlGH.Record.Direct
