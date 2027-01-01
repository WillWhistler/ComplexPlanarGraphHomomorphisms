module

public import SymPlGH.Paper.Section17GradeWire
public import SymPlGH.Evaluation.Odd.Codes.HalfBraidMoves
public import SymPlGH.Evaluation.Frames.PassageBraid

/-!
# Lemma 17.13 at the grades of `H`: sliding through the colour wire

The colour wire is a carrier `K` of the family of the grades, not a code. A closed diagram of the maps of
Lemma 17.13 slides through it: every wire of a diagram passes `K` (its passage `S` of `K` through it), the maps
`1 ⊗ f` with `f` natural for the codes and for these passages, the maps at the numbers and their adjoints slide,
and so do composites, `⊗_𝒩` and closures of strings of colour wires, whose cups pass `K` and the codes.

* `cup_rel_of_entries`: the cup relations of a passage, read in entries.
* `cupEntries_of_hom`: the cup and the cap of a carrier whose COPY cup is a map of carriers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

section Cups

variable {L U : Type} [Fintype L] [DecidableEq L] [Fintype U] [DecidableEq U]

/-- **The cup relations of a passage `S` of `U` through `L`**, from the cap and the cup of `L` carried across `S`,
in entries. -/
theorem cup_rel_of_entries (S : Matrix (L × U) (U × L) ℂ)
    (hcap : ∀ (u v : U) (y' a' : L), ∑ y, ∑ h, S (y, h) (v, y') * S (y, u) (h, a') =
      if u = v then (if y' = a' then 1 else 0) else 0)
    (hcup : ∀ (u v : U) (a y : L), ∑ z, ∑ h, S (a, h) (v, z) * S (y, u) (h, z) =
      if u = v then (if a = y then 1 else 0) else 0) :
    (∀ (y' a' : L) (v u : U),
      ∑ y, ∑ u₀, passK S v y' y u₀ * passK S u₀ a' y u = if y' = a' then (if v = u then 1 else 0) else 0) ∧
    (∀ (a y : L) (v u : U),
      ∑ a', ∑ u₀, passK S v a' a u₀ * passK S u₀ a' y u = if a = y then (if v = u then 1 else 0) else 0) := by
  constructor
  · intro y' a' v u
    have e := congrArg star (hcap u v y' a')
    simp only [star_sum, star_mul', apply_ite star, star_one, star_zero] at e
    simp only [passK, Matrix.conjTranspose_apply]
    rw [e]
    rcases eq_or_ne u v with rfl | h1 <;> rcases eq_or_ne y' a' with rfl | h2 <;> simp_all [Ne.symm]
  · intro a y v u
    have e := congrArg star (hcup u v a y)
    simp only [star_sum, star_mul', apply_ite star, star_one, star_zero] at e
    simp only [passK, Matrix.conjTranspose_apply]
    rw [e]
    rcases eq_or_ne u v with rfl | h1 <;> rcases eq_or_ne a y with rfl | h2 <;> simp_all [Ne.symm]

/-- The entries of a block of a successive passage. -/
theorem successive_block_apply {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Matrix (X × U) (U × X) ℂ) (B : Matrix (Y × U) (U × Y) ℂ) (a b : U) (x₁ : X) (y₁ : Y) (x₂ : X) (y₂ : Y) :
    passageBlock (successiveCarrierPassage A B) a b (x₁, y₁) (x₂, y₂) = ∑ h, A (x₁, h) (b, x₂) * B (y₁, a) (h, y₂) := by
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  simp only [kroneckerMap_apply, passageBlock]

/-- **The cup and the cap of a carrier are carried across the passage of every code** when its COPY cup is a map
of carriers, in entries. -/
theorem cupEntries_of_hom {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (P : F.Carrier L)
    (hcupHom : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor P)
      (SymPlGH.Evaluation.Odd.Fine.copyCupMat L)) (t : σ) :
    (∀ (u v : F.X t) (y' a' : L), ∑ y, ∑ h, P.pass t (y, h) (v, y') * P.pass t (y, u) (h, a') =
      if u = v then (if y' = a' then 1 else 0) else 0) ∧
    (∀ (u v : F.X t) (a y : L), ∑ z, ∑ h, P.pass t (a, h) (v, z) * P.pass t (y, u) (h, z) =
      if u = v then (if a = y then 1 else 0) else 0) := by
  constructor
  · intro u v y' a'
    have e := congrFun (congrFun (hcupHom.adjoint t u v) ()) (y', a')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, CodeFamily.Carrier.tensor_pass, CodeFamily.Carrier.unitC,
      coordinateCodeExchange_block, successive_block_apply, Matrix.conjTranspose_apply,
      SymPlGH.Evaluation.Odd.Fine.copyCupMat_apply, Fintype.univ_unit, Finset.sum_singleton] at e
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [← e]
    by_cases h : u = v <;> simp [h, Matrix.one_apply]
  · intro u v a y
    have e := congrFun (congrFun (hcupHom t u v) (a, y)) ()
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, CodeFamily.Carrier.tensor_pass, CodeFamily.Carrier.unitC,
      coordinateCodeExchange_block, successive_block_apply,
      SymPlGH.Evaluation.Odd.Fine.copyCupMat_apply, Fintype.univ_unit, Finset.sum_singleton] at e
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [e]
    by_cases h : u = v <;> by_cases h' : a = y <;> simp [h, h']

theorem successiveCarrier_entry {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Matrix (X × U) (U × X) ℂ) (B : Matrix (Y × U) (U × Y) ℂ) (a b : U) (x₁ : X) (y₁ : Y) (x₂ : X) (y₂ : Y) :
    successiveCarrierPassage A B ((x₁, y₁), a) (b, (x₂, y₂)) = ∑ h, A (x₁, h) (b, x₂) * B (y₁, a) (h, y₂) :=
  successive_block_apply A B a b x₁ y₁ x₂ y₂

end Cups

end SymPlGH.Paper.Section17Steps

/-! ### The four-cycle -/

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural SymPlGH.Paper.Section17Steps
open scoped Matrix Kronecker

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

local notation "Is" => Index F.dim strand
local notation "Ip" => Index F.dim pair

/-- **A generated map of two colour wires is natural for the passage of the code through them.** -/
theorem strands_natural {f : Mat F.dim (.tensor strand strand) (.tensor strand strand)}
    (hf : f ∈ F.homSpan (.tensor strand strand) (.tensor strand strand)) :
    successiveCarrierPassage (B.wordPass strand) (B.wordPass strand) * ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) * successiveCarrierPassage (B.wordPass strand) (B.wordPass strand) := by
  have nat := T.natural_right pair hf
  rw [successiveCarrier_of_hexForward _ _ _ (T.hexagon_forward pair strand strand)] at nat
  rw [← B.compress_successive_words strand strand]
  calc ((1 : Matrix (Is × Is) (Is × Is) ℂ) ⊗ₖ B.iotaᴴ) *
        successiveCarrierPassage (T.c pair strand) (T.c pair strand) * (B.iota ⊗ₖ (1 : Matrix (Is × Is) (Is × Is) ℂ)) *
        ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ f)
      = ((1 : Matrix (Is × Is) (Is × Is) ℂ) ⊗ₖ B.iotaᴴ) *
          (successiveCarrierPassage (T.c pair strand) (T.c pair strand) * ((1 : Matrix Ip Ip ℂ) ⊗ₖ f)) *
          (B.iota ⊗ₖ (1 : Matrix (Is × Is) (Is × Is) ℂ)) := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul, Matrix.mul_one]
    _ = ((1 : Matrix (Is × Is) (Is × Is) ℂ) ⊗ₖ B.iotaᴴ) *
          ((f ⊗ₖ (1 : Matrix Ip Ip ℂ)) * successiveCarrierPassage (T.c pair strand) (T.c pair strand)) *
          (B.iota ⊗ₖ (1 : Matrix (Is × Is) (Is × Is) ℂ)) := by rw [nat]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul, Matrix.mul_one]

/-- **The cup and the cap of a colour wire pass the colour wire**: the four-cycle carries the generated cup and
its adjoint across, in entries. -/
theorem fourCycle_cups (hcup : SymPlGH.Evaluation.Odd.Fine.copyCupMat Is ∈ F.homSpan .empty (.tensor strand strand)) :
    (∀ (u v : Is) (y' a' : Is), ∑ y, ∑ h, T.c strand strand (y, h) (v, y') * T.c strand strand (y, u) (h, a') =
      if u = v then (if y' = a' then 1 else 0) else 0) ∧
    (∀ (u v : Is) (a y : Is), ∑ z, ∑ h, T.c strand strand (a, h) (v, z) * T.c strand strand (y, u) (h, z) =
      if u = v then (if a = y then 1 else 0) else 0) := by
  have hex := successiveCarrier_of_hexForward _ _ _ (T.hexagon_forward strand strand strand)
  constructor
  · intro u v y' a'
    have nat := T.natural_right strand (F.adjoint_mem hcup)
    rw [hex] at nat
    have e := congrFun (congrFun nat ((), u)) (v, (y', a'))
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.conjTranspose_apply,
      SymPlGH.Evaluation.Odd.Fine.copyCupMat_apply, Matrix.one_apply, successiveCarrier_entry,
      Passage.c_empty_right, Fintype.univ_unit, Finset.sum_singleton] at e
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [← e]
    simp only [Passage.c_empty_right T strand]
    by_cases h : u = v <;> by_cases h' : y' = a' <;> simp [h, h', eq_comm]
  · intro u v a y
    have nat := T.natural_right strand hcup
    rw [hex] at nat
    have e := congrFun (congrFun nat ((a, y), u)) (v, ())
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      SymPlGH.Evaluation.Odd.Fine.copyCupMat_apply, Matrix.one_apply, successiveCarrier_entry,
      Passage.c_empty_right, Fintype.univ_unit, Finset.sum_singleton] at e
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)] at e
    simp only [ite_true] at e
    rw [e, Passage.c_empty_right T strand]
    by_cases h : u = v <;> by_cases h' : a = y <;> simp [h, h']

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates

/-! ### The wires of the diagrams at the grades of `H` -/

namespace SymPlGH.Paper.Section17GradeWire

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates
open SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly SymPlGH.Decision.Spaces Word
open SymPlGH.Paper.Section17Steps SymPlGH.Paper.StepsNumbering
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

/-- **A string of wires of a diagram**: the unit, the label wire `𝒢`, the colour wire, and tensor products. -/
inductive ColourWord
  | unit
  | label
  | colour
  | tensor (a b : ColourWord)

/-- A string of colour wires. -/
inductive ColourWord.IsColour : ColourWord → Prop
  | colour : ColourWord.IsColour .colour
  | tensor {a b : ColourWord} : a.IsColour → b.IsColour → (ColourWord.tensor a b).IsColour

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

/-- The colour wire as a wire of the family of the grades. -/
abbrev colourWireH : Wire (gradeFamily L hdiag scale frt) := ⟨ColourIdx L hdiag frt, colourCarrier L hdiag scale frt⟩

/-- The wire of a string. -/
def ColourWord.wire : ColourWord → Wire (gradeFamily L hdiag scale frt)
  | .unit => Wire.unit (gradeFamily L hdiag scale frt)
  | .label => Wire.label (gradeFamily L hdiag scale frt) ()
  | .colour => colourWireH L hdiag scale frt
  | .tensor a b => (a.wire).tensor (b.wire)

/-- **The four-cycle**, the passage of the colour wire through the colour wire. -/
abbrev fourCycle : Matrix (ColourIdx L hdiag frt × ColourIdx L hdiag frt)
    (ColourIdx L hdiag frt × ColourIdx L hdiag frt) ℂ :=
  (gradePassageT L hdiag scale frt).c strand strand

/-- **The passage of the colour wire through a string**: literal through the unit, the inverse of the passage of
the grades through the colour wire through `𝒢`, the four-cycle through a colour wire, and successive through a
tensor product. -/
def ColourWord.pass : (w : ColourWord) →
    Matrix ((w.wire L hdiag scale frt).Y × ColourIdx L hdiag frt) (ColourIdx L hdiag frt × (w.wire L hdiag scale frt).Y) ℂ
  | .unit => unitPassK (ColourIdx L hdiag frt)
  | .label => ((colourCarrier L hdiag scale frt).pass ())ᴴ
  | .colour => fourCycle L hdiag scale frt
  | .tensor a b => successiveCarrierPassage (a.pass) (b.pass)

/-- **The four-cycle is a map of carriers** from two colour wires to two colour wires. -/
theorem fourCycle_hom :
    CodeFamily.Carrier.Hom ((colourCarrier L hdiag scale frt).tensor (colourCarrier L hdiag scale frt))
      ((colourCarrier L hdiag scale frt).tensor (colourCarrier L hdiag scale frt)) (fourCycle L hdiag scale frt) :=
  fun _ a b => (matrixCarrierNaturality_iff_block _ _ _).mp
    ((gradeCoords L hdiag scale frt).strands_natural ((gradePassageT L hdiag scale frt).mem strand strand)) a b

theorem ColourWord.pass_unitary : ∀ w : ColourWord,
    (w.pass L hdiag scale frt)ᴴ * w.pass L hdiag scale frt = 1 ∧
      w.pass L hdiag scale frt * (w.pass L hdiag scale frt)ᴴ = 1
  | .unit => literal_unitary
  | .label => by
      show (((colourCarrier L hdiag scale frt).pass ())ᴴ)ᴴ * ((colourCarrier L hdiag scale frt).pass ())ᴴ = 1 ∧
        ((colourCarrier L hdiag scale frt).pass ())ᴴ * (((colourCarrier L hdiag scale frt).pass ())ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact ⟨((colourCarrier L hdiag scale frt).unitary ()).2, ((colourCarrier L hdiag scale frt).unitary ()).1⟩
  | .colour => ⟨(gradePassageT L hdiag scale frt).unitary_left strand strand,
      (gradePassageT L hdiag scale frt).unitary_right strand strand⟩
  | .tensor a b => successiveCarrierPassage_unitary _ _ (ColourWord.pass_unitary a).1 (ColourWord.pass_unitary a).2
      (ColourWord.pass_unitary b).1 (ColourWord.pass_unitary b).2

/-- **The braid relations** of the grades, a string and the colour wire. -/
theorem ColourWord.pass_braid : ∀ w : ColourWord,
    ProbeHalfBraid ((colourCarrier L hdiag scale frt).pass ()) ((w.wire L hdiag scale frt).P.pass ())
      (w.pass L hdiag scale frt)
  | .unit => probeHalfBraid_self_literal_literal _
  | .label => by
      have h := ((colourCarrier L hdiag scale frt).braid () ()).rotate
        ((colourCarrier L hdiag scale frt).unitary ()).1 ((colourCarrier L hdiag scale frt).unitary ()).2
      exact h
  | .colour => (CodeFamily.Carrier.hom_tensor_iff_braid _ _ _).mp (fourCycle_hom L hdiag scale frt) ()
  | .tensor a b => (ColourWord.pass_braid a).successiveCarrier (ColourWord.pass_braid b)

/-- The COPY cup of the colour wire is generated. -/
theorem colourCup_mem :
    SymPlGH.Evaluation.Odd.Fine.copyCupMat (ColourIdx L hdiag frt) ∈
      (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftGrades L frt))).homSpan .empty (.tensor strand strand) := by
  have h1 := (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftGrades L frt))).gen_mem
    (Sum.inl StructuralGen.copy)
  have h2 := (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftGrades L frt))).gen_mem
    (Sum.inl StructuralGen.unit)
  have h := (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftGrades L frt))).comp_mem h2 h1
  convert h using 1
  ext ⟨y, y'⟩ u
  rw [SymPlGH.Evaluation.Odd.Fine.copyCupMat_apply]
  simp [codeAlphabet, structuralAlphabet]
  erw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rcases eq_or_ne y y' with rfl | h
    · simp [copyMatrix, SymPlGH.Evaluation.Ordinary.unitMatrix]
      rfl
    · simp [copyMatrix, SymPlGH.Evaluation.Ordinary.unitMatrix, h]
      exact fun _ h' => h h'.symm
  · intro b _ hb
    simp only [copyMatrix]
    split_ifs with hh
    · exact absurd hh.1.symm hb
    · simp
  · intro hy
    exact absurd (Finset.mem_univ y) hy

variable (n : ℕ)

local notation "GF" => gradeFamily L hdiag scale frt
local notation "KC" => colourCarrier L hdiag scale frt

/-- **The maps of Lemma 17.13 at the grades of `H`**: built from `1 ⊗ f` with `f` natural for the codes and for
the passages of the colour wire, from `atnum γ` and its adjoint, by composition, `⊗_𝒩` and closures of strings of
colour wires. -/
inductive BuiltH : (a b : ColourWord) → MapN GF () n (a.wire L hdiag scale frt) (b.wire L hdiag scale frt) → Prop
  | lift {a b : ColourWord} (f : Matrix (b.wire L hdiag scale frt).Y (a.wire L hdiag scale frt).Y ℂ)
      (hf : CodeFamily.Carrier.Hom (a.wire L hdiag scale frt).P (b.wire L hdiag scale frt).P f)
      (hK : b.pass L hdiag scale frt * ((1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ) ⊗ₖ f) =
        (f ⊗ₖ (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ)) * a.pass L hdiag scale frt) :
      BuiltH a b ((GF).regularProjection () n ⊗ₖ f)
  | atnum (i : Fin (n + 2)) : BuiltH .label .unit (atnumM GF () n i)
  | atnumAdj (i : Fin (n + 2)) : BuiltH .unit .label (atnumM GF () n i)ᴴ
  | comp {a b c : ColourWord} {T : MapN GF () n (a.wire L hdiag scale frt) (b.wire L hdiag scale frt)}
      {T' : MapN GF () n (b.wire L hdiag scale frt) (c.wire L hdiag scale frt)} :
      BuiltH a b T → BuiltH b c T' → BuiltH a c (T' * T)
  | tensor {a b a' b' : ColourWord} {T : MapN GF () n (a.wire L hdiag scale frt) (b.wire L hdiag scale frt)}
      {T' : MapN GF () n (a'.wire L hdiag scale frt) (b'.wire L hdiag scale frt)} :
      BuiltH a b T → BuiltH a' b' T' → BuiltH (.tensor a a') (.tensor b b') (tensorN () n T T')
  | closure {l : ColourWord} (hl : l.IsColour)
      {T : MapN GF () n (l.wire L hdiag scale frt) (l.wire L hdiag scale frt)} :
      BuiltH l l T → BuiltH .unit .unit (closureM () n T)

/-- The two properties and the slide through the colour wire. -/
def GoodH (a b : ColourWord) (t : (b.wire L hdiag scale frt).Y → (a.wire L hdiag scale frt).Y →
    (Fin (n + 2) → (GF).X ()) → ℂ) : Prop :=
  Good GF () n (a.wire L hdiag scale frt) (b.wire L hdiag scale frt) t ∧
    SlidesK GF () n KC (a.pass L hdiag scale frt) (b.pass L hdiag scale frt) t

theorem goodH_assoc {A B l₁ l₂ : ColourWord}
    {t : ((ColourWord.tensor B (.tensor l₁ l₂)).wire L hdiag scale frt).Y →
      ((ColourWord.tensor A (.tensor l₁ l₂)).wire L hdiag scale frt).Y → (Fin (n + 2) → (GF).X ()) → ℂ}
    (h : GoodH L hdiag scale frt n (.tensor A (.tensor l₁ l₂)) (.tensor B (.tensor l₁ l₂)) t) :
    GoodH L hdiag scale frt n (.tensor (.tensor A l₁) l₂) (.tensor (.tensor B l₁) l₂) (assocT () n t) :=
  ⟨good_assoc GF () n h.1, slidesK_assoc GF () n KC h.2⟩

set_option maxHeartbeats 1000000 in
theorem goodH_pcl_colour {A B : ColourWord}
    {t : ((ColourWord.tensor B .colour).wire L hdiag scale frt).Y →
      ((ColourWord.tensor A .colour).wire L hdiag scale frt).Y → (Fin (n + 2) → (GF).X ()) → ℂ}
    (h : GoodH L hdiag scale frt n (.tensor A .colour) (.tensor B .colour) t) :
    GoodH L hdiag scale frt n A B (pclT () n t) := by
  obtain ⟨⟨hN, hR, hS⟩, hK⟩ := h
  have cv := cupVec_wire GF () n KC (colour_cup_hom L hdiag scale frt)
  have codeCups := fun c => cup_rel_of_entries ((KC).pass c)
    (cupEntries_of_hom KC (colour_cup_hom L hdiag scale frt) c).1
    (cupEntries_of_hom KC (colour_cup_hom L hdiag scale frt) c).2
  have fc := SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates.fourCycle_cups
    (T := gradePassageT L hdiag scale frt) (colourCup_mem L hdiag frt)
  have kCups := cup_rel_of_entries (fourCycle L hdiag scale frt) fc.1 fc.2
  refine ⟨⟨fun a b => inN_sum GF () n _ fun _ => hN _ _, ?_, fun c => ?_⟩, ?_⟩
  · exact commutesRight_pclOf GF () n (L := colourWireH L hdiag scale frt)
      (fun w hw y₁ y₂ => ⟨cv.2.1 w hw y₁ y₂, cv.2.2 w hw y₁ y₂⟩) hR
  · exact slidesK_pcl GF () n (CodeFamily.lineCarrier GF c) (codeCups c).1 (codeCups c).2 (hS c)
  · exact slidesK_pcl GF () n KC kCups.1 kCups.2 hK

theorem goodH_pcl {l : ColourWord} (hl : l.IsColour) :
    ∀ {A B : ColourWord} {t : ((ColourWord.tensor B l).wire L hdiag scale frt).Y →
      ((ColourWord.tensor A l).wire L hdiag scale frt).Y → (Fin (n + 2) → (GF).X ()) → ℂ},
      GoodH L hdiag scale frt n (.tensor A l) (.tensor B l) t → GoodH L hdiag scale frt n A B (pclT () n t) := by
  induction hl with
  | colour => exact fun h => goodH_pcl_colour L hdiag scale frt n h
  | @tensor a b _ _ ih₁ ih₂ =>
    intro A B t h
    have h' := ih₁ (ih₂ (goodH_assoc L hdiag scale frt n h))
    have e : pclT (A := A.wire L hdiag scale frt) (B := B.wire L hdiag scale frt)
        (L := (ColourWord.tensor a b).wire L hdiag scale frt) () n t =
        pclT () n (pclT () n (assocT (A := A.wire L hdiag scale frt) (B := B.wire L hdiag scale frt)
          (L₁ := a.wire L hdiag scale frt) (L₂ := b.wire L hdiag scale frt) () n t)) :=
      (pclT_assoc GF () n t).symm
    rw [e]
    exact h'

theorem goodH_closure {l : ColourWord} (hl : l.IsColour)
    {t : (l.wire L hdiag scale frt).Y → (l.wire L hdiag scale frt).Y → (Fin (n + 2) → (GF).X ()) → ℂ}
    (h : GoodH L hdiag scale frt n l l t) :
    GoodH L hdiag scale frt n .unit .unit (closureT () n t) := by
  have e : closureT () n t = pclT (L := l.wire L hdiag scale frt) () n (unitLT () n t) := by
    funext a b; simp [closureT, pclT, unitLT]
  rw [e]
  exact goodH_pcl L hdiag scale frt n hl (A := .unit) (B := .unit)
    ⟨good_unitL GF () n h.1, slidesK_unitL GF () n KC h.2⟩

/-- **Every map of the class has elements with the two properties and slides through the colour wire.** -/
theorem builtH_good (full : Fintype.card ((GF).X ()) = n + 2) {a b : ColourWord}
    {T : MapN GF () n (a.wire L hdiag scale frt) (b.wire L hdiag scale frt)}
    (h : BuiltH L hdiag scale frt n a b T) : ∃ t, GoodH L hdiag scale frt n a b t ∧ T = toMap () n t := by
  induction h with
  | lift f hf hK =>
    exact ⟨_, ⟨good_lift GF () n _ _ f hf, slidesK_lift GF () n KC _ _ f hK
      (ColourWord.pass_unitary L hdiag scale frt _).2 (ColourWord.pass_unitary L hdiag scale frt _).1⟩,
      toMap_lift GF () n f⟩
  | atnum i => exact ⟨_, ⟨good_atnum GF () n full i, slidesK_atnum GF () n KC full i⟩, toMap_atnum GF () n i⟩
  | atnumAdj i =>
    exact ⟨_, ⟨good_atnumAdj GF () n full i, slidesK_atnumAdj GF () n KC full i⟩, toMap_atnumAdj GF () n i⟩
  | comp _ _ ih ih' =>
    obtain ⟨t, ht, rfl⟩ := ih
    obtain ⟨t', ht', rfl⟩ := ih'
    exact ⟨_, ⟨good_comp GF () n ht.1 ht'.1, slidesK_comp GF () n KC ht.2 ht'.2⟩, toMap_comp GF () n t t'⟩
  | @tensor a _ _ _ _ _ _ _ ih ih' =>
    obtain ⟨t, ht, rfl⟩ := ih
    obtain ⟨t', ht', rfl⟩ := ih'
    exact ⟨_, ⟨good_tensor GF () n ht.1 ht'.1, slidesK_tensor GF () n KC ht.1.1 ht'.1.1
      (ColourWord.pass_braid L hdiag scale frt a) (ColourWord.pass_unitary L hdiag scale frt a) ht.2 ht'.2⟩,
      toMap_tensor GF () n t t' ht'.1.1⟩
  | closure hl _ ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    exact ⟨_, goodH_closure L hdiag scale frt n hl ht, toMap_closure GF () n t⟩

/-- **Lemma 17.13 (sliding), at the grades of `H`.** With `|Γ| = n + 2` numbers, let `U` be a map of `𝒩` obtained,
by composition, by `⊗_𝒩` and by closures of strings of colour wires, from maps `1 ⊗ f` with `f` natural for the
passages of the grades and of the colour wire (the structural maps) and from the maps `atnum γ` and their adjoints.
Then `U` is the multiplication by an element `ζ` of the centre of `𝒩`, and the characters of `ζ` agree at two base
points `e`, `e'` that the colour wire links, `e (𝒩 ⊗ C) e' ≠ 0`: the character of `ζ` is the same at all base points
of a linked class. -/
theorem sliding_maps_H_core (full : Fintype.card (liftGrades L frt).A = n + 2)
    {U : MapN GF () n (Wire.unit GF) (Wire.unit GF)} (hU : BuiltH L hdiag scale frt n .unit .unit U) :
    ∃ ζ : (Fin (n + 2) → (GF).X ()) → ℂ, IsCentral GF () n ζ ∧
      (∀ k k' : Fin (n + 2) → (GF).X (),
        U (k, ()) (k', ()) = (leftMulM ((GF).regularMul () n) ζ * (GF).regularProjection () n) k k') ∧
      ∀ (e e' : (Fin (n + 2) → (GF).X ()) → ℂ), BasePoint GF () n e → BasePoint GF () n e' →
        leftAct GF () n e * rightAct GF () n ((KC).pass ()) e' ≠ 0 →
        ∀ r r' : ℂ, prod GF () n e ζ = r • e → prod GF () n e' ζ = r' • e' → r = r' := by
  have full' : Fintype.card ((GF).X ()) = n + 2 := by rw [card_grades, full]
  obtain ⟨t, ⟨⟨hN, hR, _⟩, hK⟩, rfl⟩ := builtH_good L hdiag scale frt n full' hU
  set z := t () () with hz
  have zN : InN GF () n z := hN () ()
  have cen : ∀ w, InN GF () n w → prod GF () n w z = prod GF () n z w := by
    intro w hw
    have e : ∑ c : Unit, prod GF () n ((Wire.unit GF).pv () n c () w) (t () c) =
        ∑ c : Unit, prod GF () n (t c ()) ((Wire.unit GF).pv () n () c w) := hR w hw () ()
    simp only [Fintype.univ_unit, Finset.sum_singleton, pv_unit GF () n hw] at e
    exact e
  have hcen : IsCentral GF () n z := ⟨zN, fun w hw => (cen w hw).symm⟩
  have hUO : rightMulM ((GF).regularMul () n) z * (GF).regularProjection () n =
      rightMulM ((GF).regularMul () n) z := rightMulM_regularProjection GF () n z
  have hl : ∀ x, InN GF () n x → rightMulM ((GF).regularMul () n) z * leftMulM ((GF).regularMul () n) x =
      leftMulM ((GF).regularMul () n) x * rightMulM ((GF).regularMul () n) z :=
    fun x _ => SymPlGH.Paper.NumberedWires.rightMulM_leftMulM GF () n x z
  have hr : ∀ x, InN GF () n x → rightMulM ((GF).regularMul () n) z * rightMulM ((GF).regularMul () n) x =
      rightMulM ((GF).regularMul () n) x * rightMulM ((GF).regularMul () n) z := by
    intro x hx
    rw [rightMulM_mul_rightMulM, rightMulM_mul_rightMulM, cen x hx]
  have hlm : rightMulM ((GF).regularMul () n) z = leftMulM ((GF).regularMul () n) z * (GF).regularProjection () n :=
    rightMulM_eq_leftMulM_of_central GF () n hcen
  refine ⟨z, hcen, fun k k' => ?_, fun e e' he he' hlink r r' hr₁ hr₂ => ?_⟩
  · show rightMulM ((GF).regularMul () n) (t () ()) k k' = _
    rw [← hz, hlm]
  · have cz := colPassK_of_slidesK_unit GF () n KC hK
    obtain ⟨ζ, hζ, hUζ, link⟩ := sliding GF () n KC (rightMulM ((GF).regularMul () n) z) hUO hl hr
      (slide_of_colPassK GF () n KC cz)
    have eq : ζ = z := by
      have h1 := leftMulM_proj_unit GF () n ζ hζ.1
      rw [← hUζ, rightMulM_unit GF () n zN] at h1
      exact h1.symm
    rw [← eq] at hr₁ hr₂
    exact link e e' he he' hlink r r' hr₁ hr₂

end SymPlGH.Paper.Section17GradeWire
