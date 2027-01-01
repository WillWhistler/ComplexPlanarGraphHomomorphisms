module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixAbsorb

/-!
# The record and the atom sets of the prefix witness of a type Q record

See Lemmas 17.26, 17.24 and 17.27.

* The record is the average over the exterior labels of the closed values (the loop average): it vanishes exactly
  where the sum of the closed values does (`qLinks_hrec_of`), and it is a scaled fibre reading, as the sum of the closed
  values is (`qLinks_hrecP_of`). These are the fields `hrec` and `hrecP` of `QCapLinks`.
* The atoms of the prefixes of whole groups are atoms of the compiled expression (`atoms_prefixExpr_sub`), so the atom
  sets of the frames are the compiled atoms with the pure cups (`qBentSet`): the inclusions of `qLinks_hk_of`
  (`qBentSet_prefix`, `qBentSet_cup`) and of `qLinks_hKl_of` (`qLastAtoms_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Sets

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W)

/-- **The atom set of the comparison frames**: the atoms of the compiled expression and every pure cup. -/
def qBentSet (groups : List (Group N W)) : Set (BentAtom Tb N) :=
  {x | Sum.elim (fun a => a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups) (fun _ => True) x}

/-- Every compiled letter is in the bent set. -/
theorem qBentSet_cup (groups : List (Group N W)) (x : CompiledLetter N) : Sum.inr x ∈ qBentSet ρ groups := trivial

/-- **The atoms of a prefix of whole groups lie in the atom set of the comparison frames.** -/
theorem qBentSet_prefix (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ)
    (l um r : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ um ++ r).map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ um ++ r, eb⟩) :
    ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0),
      Sum.inl a ∈ qBentSet ρ groups :=
  atoms_prefixExpr_sub ρ (stdConfig ρ.words) groups hrun j eb hb

/-- **The atoms of the decorated expression of all the groups are compiled atoms.** -/
theorem qLastAtoms_mem (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩) :
    ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0),
      a ∈ {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} :=
  atoms_prefixExpr_sub ρ (stdConfig ρ.words) groups hrun groups.length eb (by rw [List.take_length]; exact hb)

end Sets

/-- **A value that is a nonzero multiple of another over the complex embedding vanishes exactly where it does.** -/
theorem ne_zero_iff_of_avg {K : Type} [Field K] (κ : K →+* ℂ) (n : ℕ) (hn : 0 < n) (rec S : K)
    (havg : κ rec = (n : ℂ)⁻¹ * κ S) : rec ≠ 0 ↔ S ≠ 0 := by
  have hne : ∀ x : K, x ≠ 0 ↔ κ x ≠ 0 := fun x =>
    ⟨fun h e => h (κ.injective (by rw [e, map_zero])), fun h e => h (by rw [e, map_zero])⟩
  rw [hne rec, hne S, havg]
  have : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  exact ⟨fun h e => h (by rw [e, mul_zero]), fun h => mul_ne_zero this h⟩

section Record

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] {κ : L.K →+* ℂ}
  {e : Fin D ≃ Fin Dp} {sd : ℕ} [NeZero sd] {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) L.K)
  (groups : List (Group N W))
  (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
  (record : (Fin kt → Fin D) → L.K)
  -- the record is the average over the exterior labels of the closed values
  (havg : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter)),
    buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ → ∀ z,
      κ (record z) = (Fintype.card J₀ : ℂ)⁻¹ *
        κ (∑ x : J₀, lvalB (Mo z) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
          (atLabel x, ()) (atLabel x, ())))

include hrun havg in
/-- **The record vanishes exactly where the sum of the closed values does** (the field `hrec` of `QCapLinks`). -/
theorem qLinks_hrec_of (hJ : Nonempty J₀) (z : Fin kt → Fin D) :
    record z ≠ 0 ↔ ∑ x, qLastVal ρ (qKerL (N := N) (sOf ρ) Mo) groups z x ≠ 0 := by
  obtain ⟨eb, hb, hval⟩ := qLastVal_eq_lvalB ρ Mo groups hrun
  simp only [hval]
  exact ne_zero_iff_of_avg κ _ Fintype.card_pos _ _ (havg eb hb z)

include hrun havg in
/-- **The record is a scaled fibre reading** (the field `hrecP` of `QCapLinks`; Lemma 17.24): the sum of the closed
values is one through the loop average, and the record is a nonzero multiple of it. -/
theorem qLinks_hrecP_of {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀) (σ : L.K →+* L.K)
    {S₀ : Set (RefAtom (withReaders Tb.signature))}
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (FA : AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ S₀ kt Mo Wf)
    (hS : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ →
      ∀ a ∈ PExpr.atoms (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0), a ∈ S₀) :
    record = 0 ∨ record ∈ (readingFamily C (L.toMatrixValuePresentation D) κ e x₀ O hO).scaled.functions kt := by
  obtain ⟨eb, hb⟩ := buildLayers_of_run ρ [.even] [] _ hrun
  obtain ⟨c, hc, f, hf, hfe⟩ := sum_mem_scaled_of_loop hO FA.toAtomRelL
    (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0) (hS eb hb) x₀ hL
  have : Nonempty J₀ := ⟨x₀⟩
  have hJ : (Fintype.card J₀ : L.K) ≠ 0 := by
    intro h0
    have h1 := congrArg κ h0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h1
    exact Fintype.card_ne_zero h1
  refine Or.inr ⟨(Fintype.card J₀ : (L.toMatrixValuePresentation D).K)⁻¹ * c, mul_ne_zero (inv_ne_zero hJ) hc, f,
    hf, funext fun z => ?_⟩
  have hr : record z = (Fintype.card J₀ : L.K)⁻¹ *
      ∑ x : J₀, lvalB (Mo z) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
        (atLabel x, ()) (atLabel x, ()) :=
    κ.injective (by rw [havg eb hb z, map_mul, map_inv₀, map_natCast])
  rw [hr]
  exact (congrArg (fun y => (Fintype.card J₀ : L.K)⁻¹ * y) (congrFun hfe z)).trans (mul_assoc _ _ _).symm

end Record

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
