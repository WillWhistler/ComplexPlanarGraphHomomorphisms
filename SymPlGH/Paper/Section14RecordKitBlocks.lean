module

public import SymPlGH.Paper.WireSystemRealisableBundle
public import SymPlGH.Paper.WireSystemRouteLaws
public import SymPlGH.Decision.Even.Exist.WholeTable
public import SymPlGH.Decision.Even.Open.KitLaws

/-!
# The kit of the evaluation at the matrix of the datum: the wire types and the laws (W1) to (W4)

Lemma 14.13 provides a wire system with base vectors at the matrix `W` of the datum (`RouteWireSystem`). Its laws
hold on the strings based at the source one: a wire type of the system is a based string of letters of the table, the
range of the squares followed by a displacement wire, a bank current or the string of a readout. This file reads the
wire system as a kit of the evaluation (`OpenKit`) over `ℂ`, through the complex embedding of the field of the letters:

* the wire types are a list of based strings (`KitBlocks`), each one letter of the kit whose dimension is the number of
  assignments of its string; its passages are the passages of the string (`Section14RecordKit.kit`);
* the listed readouts of each side are readouts of the system on the dual of one wire type;
* the Hadamard matrix is `W` read in `ℂ`, of order `n` (`kit_H`).

`kitLaws` proves the laws of the kit: (W1) the Hadamard matrix and its nonzero order, (W2) the magic arrays of the
passages with the transposed arrays on the duals, (W3) the source cube of every string of wire types, and (W4) the own
and the opposite squares of the listed readouts.

Lemma 14.13 and Lemma 14.4 (the wire system), proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators Matrix

/-! ## Hadamard matrices through a star homomorphism -/

theorem isHadamard_map {K : Type} [Field K] [StarRing K] (φ : K →+* ℂ) (star_map : ∀ z, φ (star z) = star (φ z))
    {q : ℕ} {H : Matrix (Fin q) (Fin q) K} (had : H.IsHadamard) : (H.map φ).IsHadamard := by
  have mapStar : ∀ A : Matrix (Fin q) (Fin q) K, Aᴴ.map φ = (A.map φ)ᴴ := by
    intro A
    ext a b
    simp [Matrix.conjTranspose_apply, star_map]
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · have u := had.apply_mem i j
    rw [Unitary.mem_iff] at u ⊢
    simp only [Matrix.map_apply, ← star_map, ← map_mul, u.1, u.2, map_one, and_self]
  · rw [← mapStar, ← Matrix.map_mul, had.mul_conjTranspose]
    ext a b
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite φ]
  · rw [← mapStar, ← Matrix.map_mul, had.conjTranspose_mul]
    ext a b
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite φ]

/-! ## Words of one letter -/

theorem sumOver_single {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (x : Letter) (f : List ℕ → M) :
    sumOver dim [x] f = ∑ a : Fin (dim x.1), f [a.val] := rfl

theorem valid_single {dim : ℕ → ℕ} {x : Letter} {y : List ℕ} (h : Valid dim [x] y) :
    ∃ y₀, y = [y₀] ∧ y₀ < dim x.1 := by
  cases h with
  | cons h₁ h₂ => cases h₂; exact ⟨_, rfl, h₁⟩

theorem wordBlock_single {K : Type} [CommRing K] (n : ℕ) (h : Blocks K) (x : Letter) {j : ℕ} (hj : j < n)
    (i a' a : ℕ) : wordBlock n h [x] j i [a'] [a] = h x j i a' a := by
  simp only [wordBlock]
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
  · simp
  · intro k _ hk
    have : j ≠ k.val := fun e => hk (Fin.ext e.symm)
    simp [this]
  · simp

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **The wire types and the listed readouts of the kit** (Lemma 14.13: the wire types are based strings): the string
`wl c` of every wire type `c`, the wire types `0, …, nb - 1` being listed, each a string of letters of the table based
at the source one; and for each side the listed readouts, each a readout `label` of the table of that side on the
string of the wire type `block` (the readout of the kit then reads the dual of that wire type). -/
structure KitBlocks where
  wl : ℕ → Word
  nb : ℕ
  old : ∀ c, ∀ a ∈ wl c, a.1 ∈ (routeLetters X).oldLetters
  based : ∀ c, PathChain (routeLetters X).letterPath 1 (wl c)
  decs : Bool → List ℕ
  label : Bool → ℕ → ℕ
  block : Bool → ℕ → ℕ
  labelMem : ∀ s, ∀ d ∈ decs s, label s d ∈ (𝕋).decoders s
  blockLt : ∀ s, ∀ d ∈ decs s, block s d < nb
  blockNe : ∀ s, ∀ d ∈ decs s, wl (block s d) ≠ []

variable {X}

/-- The entry of the listed readout `d` of the side `s` at the colour `c`, on an index of the dual of its wire type:
the readout of the table on the string of the wire type, read at the digits of the index. -/
def KitBlocks.decEntry (B : KitBlocks X) (s : Bool) (d c : ℕ) (z : List ℕ) : ℂ :=
  (routeLetters X).K.complexEmbedding ((𝕋).old.coupon (B.label s d) [] (B.wl (B.block s d) ++ [((if s then (𝕋).L.strandR else (𝕋).L.strandL), false)])
    (unflat (dimsOf (routeLetters X).dim (B.wl (B.block s d))) (z.headD 0) ++ [c]) [])

/-- **The kit of the evaluation at the matrix of the datum** (Lemma 14.13): `q` colours; the wire types, each of the
dimension of its string, with the passages of their strings read in `ℂ`; the listed readouts on the duals of their
wire types; and the matrix of the datum read in `ℂ`. -/
def kit (B : KitBlocks X) : OpenKit where
  q := (𝕋).q
  dim := wholeDim (routeLetters X).dim B.wl
  pass s := wholeBlocks (routeLetters X).dim B.wl q (tableBlocksC (routeLetters X) s)
  decWord s d := [(B.block s d, true)]
  decEntry := B.decEntry
  H := (𝕋).H.map (routeLetters X).K.complexEmbedding

/-- The listed letters of the kit: the listed wire types with nonempty strings. -/
def KitBlocks.letters (B : KitBlocks X) : List ℕ := (List.range B.nb).filter fun c => !(B.wl c).isEmpty

theorem KitBlocks.mem_letters (B : KitBlocks X) {c : ℕ} : c ∈ B.letters ↔ c < B.nb ∧ B.wl c ≠ [] := by
  simp [KitBlocks.letters, List.isEmpty_iff]

theorem kit_H (B : KitBlocks X) (a b : Fin q) :
    (kit B).H a b = D.presentation.field.complexEmbedding (D.presentation.block a b) := by
  show (routeLetters X).K.complexEmbedding ((𝕋).H a b) = _
  rw [routeTable_H X a b]
  exact (routeLetters X).ι_emb _

/-- The crossing at the source one, read in `ℂ`, is the crossing of the Hadamard matrix of the kit. -/
theorem crossingC_one (B : KitBlocks X) :
    crossingC (routeLetters X) 1 = sOne (kit B).H := by
  funext f c y x
  refine crossingEntry_map_eq (routeLetters X).K.complexEmbedding (routeLetters X).star_emb _ _ (fun i j => ?_) f c y x
  show (routeLetters X).K.complexEmbedding ((routeLetters X).ι (D.presentation.block i j) ^ 1) = (routeLetters X).K.complexEmbedding ((𝕋).H i j)
  rw [routeTable_H X i j, pow_one]

/-! ## The laws -/

theorem kit_mate (B : KitBlocks X) (s : Bool) (x : Letter) (j i a b : ℕ) :
    (kit B).pass s (x.1, !x.2) j i a b = (kit B).pass s x i j b a := by
  obtain ⟨c, o⟩ := x
  cases o <;> simp [kit, wholeBlocks]

theorem kit_magic (B : KitBlocks X) (s : Bool) : MagicBlocks (kit B).dim B.letters (kit B).q ((kit B).pass s) :=
  magicBlocks_whole (wl := B.wl) (magicBlocks_C (routeLetters X) s) B.letters fun c _ a ha => B.old c a ha

theorem kit_letterCube (B : KitBlocks X) (a : Letter) :
    LetterCube (kit B).dim (kit B).q ((kit B).pass false) ((kit B).pass true) a
      (crossingC (routeLetters X) 1) (crossingC (routeLetters X) 1) := by
  have base : ∀ c, LetterCube (kit B).dim (kit B).q ((kit B).pass false) ((kit B).pass true) (c, false)
      (crossingC (routeLetters X) 1) (crossingC (routeLetters X) 1) := fun c =>
    letterCube_whole (wl := B.wl) (x := c) (wordCube_C (routeLetters X) (B.wl c) (B.old c) (B.based c))
  obtain ⟨c, o⟩ := a
  cases o
  · exact base c
  · have symm : ∀ f c' y x, crossingC (routeLetters X) 1 f c' y x = crossingC (routeLetters X) 1 x y c' f :=
      fun f c' y x => congrArg (routeLetters X).K.complexEmbedding (unitCrossing_symm D (routeLetters X).ι 1 f c' y x)
    exact LetterCube.dual (base c) (fun j i a b => kit_mate B false (c, false) j i a b)
      (fun j i a b => kit_mate B true (c, false) j i a b) symm symm

theorem pathChain_const : ∀ (W : Word), PathChain (fun _ => ((1 : ℕ), (1 : ℕ))) 1 W
  | [] => rfl
  | a :: W => by
      obtain ⟨c, o⟩ := a
      cases o <;> exact ⟨rfl, pathChain_const W⟩

theorem kit_cube (B : KitBlocks X) (W : Word) :
    WordCube (kit B).dim (kit B).q ((kit B).pass false) ((kit B).pass true) W (sOne (kit B).H) (sOne (kit B).H) := by
  rw [← crossingC_one B]
  exact wordCube_of_chain (fun _ => crossingC (routeLetters X) 1) (fun _ => (1, 1)) (List.map Prod.fst W)
    (fun a _ => kit_letterCube B a) W 1 (fun a ha => List.mem_map_of_mem ha) (pathChain_const W)

/-- **A sum over the dual of one wire type against its passage** is the sum over the assignments of its string, the
passage read through the mates. -/
theorem sum_dualBlock (B : KitBlocks X) (s : Bool) (b : ℕ) (F : List ℕ → (routeLetters X).K.K) {j i : ℕ}
    (hj : j < (𝕋).q) (y₀ : ℕ) :
    sumOver (kit B).dim [(b, true)] (fun y' =>
        (routeLetters X).K.complexEmbedding (F (unflat (dimsOf (routeLetters X).dim (B.wl b)) (y'.headD 0))) *
          wordBlock (kit B).q ((kit B).pass s) [(b, true)] j i y' [y₀]) =
      (routeLetters X).K.complexEmbedding (sumOver (routeLetters X).dim (B.wl b) (fun z' =>
        wordBlock (𝕋).q ((routeLetters X).pass s) (B.wl b) i j
          (unflat (dimsOf (routeLetters X).dim (B.wl b)) y₀) z' * F z')) := by
  rw [sumOver_single]
  have key : ∀ a : Fin ((kit B).dim (b, true).1),
      (routeLetters X).K.complexEmbedding (F (unflat (dimsOf (routeLetters X).dim (B.wl b)) ([a.val].headD 0))) *
          wordBlock (kit B).q ((kit B).pass s) [(b, true)] j i [a.val] [y₀] =
        (routeLetters X).K.complexEmbedding (wordBlock (𝕋).q ((routeLetters X).pass s) (B.wl b) i j
          (unflat (dimsOf (routeLetters X).dim (B.wl b)) y₀) (unflat (dimsOf (routeLetters X).dim (B.wl b)) a.val) *
            F (unflat (dimsOf (routeLetters X).dim (B.wl b)) a.val)) := by
    intro a
    rw [wordBlock_single (kit B).q _ _ (show j < (kit B).q from hj), map_mul, map_wordBlock]
    simp only [kit, wholeBlocks, List.headD_cons, ↓reduceIte]
    exact mul_comm _ _
  rw [Finset.sum_congr rfl fun a _ => key a, ← map_sum]
  congr 1
  exact sum_whole_eq_sumOver (dimE := (routeLetters X).dim) (wl := B.wl) b
    (fun z' => wordBlock (𝕋).q ((routeLetters X).pass s) (B.wl b) i j
      (unflat (dimsOf (routeLetters X).dim (B.wl b)) y₀) z' * F z')

/-- The entry of a listed readout at a colour, on an index of the dual of its wire type. -/
theorem decEntry_eq (B : KitBlocks X) (s : Bool) (d c : ℕ) (z : List ℕ) :
    (kit B).decEntry s d c z = (routeLetters X).K.complexEmbedding ((𝕋).old.coupon (B.label s d) []
      (B.wl (B.block s d) ++ [((if s then (𝕋).L.strandR else (𝕋).L.strandL), false)])
      (unflat (dimsOf (routeLetters X).dim (B.wl (B.block s d))) (z.headD 0) ++ [c]) []) := rfl

/-- **(W4) The own square of a listed readout.** -/
theorem kit_own (W : RouteWireSystem X) (B : KitBlocks X) (s : Bool) {d : ℕ} (hd : d ∈ B.decs s) :
    OwnSquare (kit B).q (kit B).dim ((kit B).pass s) ((kit B).decWord s d) ((kit B).decEntry s d) := by
  intro i j hi hj y vy
  obtain ⟨y₀, rfl, hy₀⟩ := valid_single vy
  have hy : y₀ < (dimsOf (routeLetters X).dim (B.wl (B.block s d))).prod := hy₀
  have e := sum_dualBlock B s (B.block s d) (fun z' => (𝕋).old.coupon (B.label s d) []
    (B.wl (B.block s d) ++ [((if s then (𝕋).L.strandR else (𝕋).L.strandL), false)]) (z' ++ [j]) []) hj y₀ (i := i)
  simp only [decEntry_eq]
  refine e.trans ?_
  have r := W.ownSquare s (B.label s d) (B.labelMem s d hd) (B.wl (B.block s d)) (B.old _) i j hi hj _ (valid_unflat hy)
  refine (congrArg (routeLetters X).K.complexEmbedding r).trans ?_
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl]; rfl
  · rw [if_neg h, if_neg h, map_zero]

/-- The crossing of the table read in `ℂ` is the crossing of the Hadamard matrix of the kit. -/
theorem crossing_map (B : KitBlocks X) (f c y x : ℕ) :
    (routeLetters X).K.complexEmbedding (crossingEntry (𝕋).H f c y x) = crossingEntry (kit B).H f c y x :=
  crossingEntry_map_eq _ (routeLetters X).star_emb _ _ (fun _ _ => rfl) f c y x

/-- **(W4) The opposite square of a listed readout of the side `R`.** -/
theorem kit_oppR (W : RouteWireSystem X) (B : KitBlocks X) {d : ℕ} (hd : d ∈ B.decs true) :
    OppSquareR (kit B).q (kit B).H (kit B).dim ((kit B).pass false) ((kit B).decWord true d)
      ((kit B).decEntry true d) := by
  intro x f c hx hf hc y vy
  obtain ⟨y₀, rfl, hy₀⟩ := valid_single vy
  have hy : y₀ < (dimsOf (routeLetters X).dim (B.wl (B.block true d))).prod := hy₀
  have e := sum_dualBlock B false (B.block true d) (fun z' => (𝕋).old.coupon (B.label true d) []
    (B.wl (B.block true d) ++ [((if true then (𝕋).L.strandR else (𝕋).L.strandL), false)]) (z' ++ [c]) []) hf y₀
    (i := x)
  simp only [decEntry_eq]
  refine Eq.trans ?_ e.symm
  have r := W.oppositeSquareR (B.label true d) (B.labelMem true d hd) (B.wl (B.block true d)) (B.old _) x c f hx hc hf
    _ (valid_unflat hy)
  refine Eq.trans ?_ (congrArg (routeLetters X).K.complexEmbedding r)
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul, (routeLetters X).star_emb, crossing_map B]
  rfl

/-- **(W4) The opposite square of a listed readout of the side `L`.** -/
theorem kit_oppL (W : RouteWireSystem X) (B : KitBlocks X) {d : ℕ} (hd : d ∈ B.decs false) :
    OppSquareL (kit B).q (kit B).H (kit B).dim ((kit B).pass true) ((kit B).decWord false d)
      ((kit B).decEntry false d) := by
  intro y f c hy hf hc z vz
  obtain ⟨z₀, rfl, hz₀⟩ := valid_single vz
  have hz : z₀ < (dimsOf (routeLetters X).dim (B.wl (B.block false d))).prod := hz₀
  have e := sum_dualBlock B true (B.block false d) (fun z' => (𝕋).old.coupon (B.label false d) []
    (B.wl (B.block false d) ++ [((if false then (𝕋).L.strandR else (𝕋).L.strandL), false)]) (z' ++ [f]) []) hc z₀
    (i := y)
  simp only [decEntry_eq]
  refine Eq.trans ?_ e.symm
  have r := W.oppositeSquareL (B.label false d) (B.labelMem false d hd) (B.wl (B.block false d)) (B.old _) y f c hy
    hf hc _ (valid_unflat hz)
  refine Eq.trans ?_ (congrArg (routeLetters X).K.complexEmbedding r)
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, crossing_map B]
  rfl

/-- **The laws of the kit** (Lemma 14.4: (W1) to (W4)) at the matrix of the datum: the Hadamard matrix of nonzero
order, the magic passages with their mates, the readouts with their own and opposite squares, and the source cube of
every string of wire types. -/
theorem kitLaws (W : RouteWireSystem X) (B : KitBlocks X) : KitLaws (kit B) B.letters B.decs where
  hadamard := isHadamard_map _ (routeLetters X).star_emb W.hadamard
  q_ne := by
    have h : ((𝕋).q : (routeLetters X).K.K) ≠ 0 := W.q_nonzero
    exact_mod_cast fun e : (𝕋).q = 0 => h (by rw [e, Nat.cast_zero])
  magic s := kit_magic B s
  mate s x _ j i a b := kit_mate B s x j i a b
  decLetters s d hd x hx := by
    simp only [kit, List.mem_singleton] at hx
    rw [hx]
    exact B.mem_letters.2 ⟨B.blockLt s d hd, B.blockNe s d hd⟩
  decOwn s d hd := kit_own W B s hd
  decOppL d hd := kit_oppL W B hd
  decOppR d hd := kit_oppR W B hd
  cube W' _ := kit_cube B W'

end Route

end SymPlGH.Paper.Section14RecordKit
