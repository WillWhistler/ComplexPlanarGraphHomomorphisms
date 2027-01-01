module

public import SymPlGH.Even.Direct.Elim.ElimFramesFree
public import SymPlGH.Even.Direct.Lifted.LiftedRouteReads
public import SymPlGH.Even.Direct.Lifted.LiftedElimReads
public import SymPlGH.Even.Direct.CompactShared

/-!
# The leaves, the frames and the coded oracle table of a compiled state at the typed datum

Lemmas 14.34 and 14.37, read at the typed datum. At a tuple in the domain of
the entry (`RouteDom`) the leaves of the lifts (`liftLeaf`: the decoded label and the twist of the occurrence at its
lift) read the tuple by `VarReadTD` (`varReadsL_tdLeaf`) and carry the twists of the variables, and the frames of
twists `ν` are admissible (`admTD_tdLeaf`). The oracle table of an instrumented state, its members coded by their
places in the list of its members (`codedTable`), read at the values of the members (`codedValue`) is the oracle of
the state (`codedTable_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The coded oracle table -/

section Coded

variable {R₀ : RecordDatum L} {n : ℕ} {S : CouponSignature n}

/-- The members of the oracle values of a table, one after the other. -/
def tableTerms (ts : List (ℕ × DecoSel R₀ AccTerm)) : List AccTerm := ts.flatMap fun t => selMembers t.2

/-- **The oracle table with its members coded** by their places in the list of its members. -/
def codedTable (ts : List (ℕ × DecoSel R₀ AccTerm)) : List (ℕ × DecoSel R₀ ℕ) :=
  ts.map fun t => (t.1, t.2.map fun a => (tableTerms ts).idxOf a)

/-- The value of a coded member: the member at its place, evaluated. -/
def codedValue {G : Type} [Group G] (ts : List (ℕ × DecoSel R₀ AccTerm)) (leaf fr : ℕ → G) (m : ℕ) : G :=
  ((tableTerms ts).getD m .one).eval leaf fr

/-- **The coded oracle table read at the values of the members is the oracle of the state.** -/
theorem codedTable_spec {G : Type} [Group G] (x : NodeWG S R₀) (leaf fr : ℕ → G) (k : ℕ) :
    (((codedTable x.2.2.1).lookup k).getD (.lit [])).map (codedValue x.2.2.1 leaf fr) = nodeO leaf fr x k := by
  unfold nodeO codedTable
  have e : (x.2.2.1.map fun t => (t.1, t.2.map fun a => (tableTerms x.2.2.1).idxOf a)).lookup k =
      (x.2.2.1.lookup k).map fun σ => σ.map fun a => (tableTerms x.2.2.1).idxOf a :=
    lookup_map_key (fun (_ : ℕ) (σ : DecoSel R₀ AccTerm) => σ.map fun a => (tableTerms x.2.2.1).idxOf a) x.2.2.1 k
  rw [e]
  cases hk : x.2.2.1.lookup k with
  | none => rfl
  | some σ =>
      simp only [Option.map_some, Option.getD_some, decoSel_map_map]
      refine decoSel_map_congr σ fun m hm => ?_
      have hmem : m ∈ tableTerms x.2.2.1 :=
        List.mem_flatMap.mpr ⟨(k, σ), lookup_some_mem_pair _ hk, hm⟩
      show ((tableTerms x.2.2.1).getD ((tableTerms x.2.2.1).idxOf m) .one).eval leaf fr = m.eval leaf fr
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]

end Coded

/-! ## The leaves and frames at the typed datum -/

section Leaves

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (outP : CExpr R₀.signature → H)

/-- **The leaves at the lifts in the group of the members.** -/
def tdLeaf (c : CExpr R₀.signature) (y : List (Fin d)) (j : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] H :=
  ⟨(liftLeaf T code outP c y j).1, (liftLeaf T code outP c y j).2⟩

/-- **The frames of twists `ν` in the group of the members.** -/
def tdFrames (ν : ℕ → H) (j : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] H := SemidirectProduct.inr (ν j)

/-- **The leaves at the lifts and the frames of twists `ν` are admissible at the root lift.** -/
theorem admTD_tdLeaf (ν : ℕ → H) (c : CExpr R₀.signature) (y : List (Fin d)) :
    AdmTD hτ outP ν 1 c (tdLeaf T hτ code outP c y) (tdFrames T hτ ν) := by
  refine ⟨fun i _ => ?_, fun j => SemidirectProduct.right_inr _⟩
  show (liftLeaf T code outP c y i).2 = varTwist T ((CExpr.occLifts outP 1 c).getD i none)
  rw [liftLeaf_snd]
  unfold liftLeafTwist
  rw [List.getD_eq_getElem?_getD]
  rcases h : (CExpr.occLifts outP 1 c)[i]? with _ | _ | ⟨k, ρ⟩ <;> rfl

/-- **The leaves at the lifts read a tuple of the domain of the entry** by `VarReadTD`: one label per variable, every
label decoding at the kind of its variable. -/
theorem varReadsL_tdLeaf (c : CExpr R₀.signature) (y : List (Fin d)) (hlen : y.length = nVars c)
    (hdec : ∀ (j : ℕ) (k : Option (Fin R₀.letters)) (t : Fin d), (CExpr.varKinds c)[j]? = some k → y[j]? = some t →
      LabelDecodesL R₀.readerCount code k t) :
    VarReadsL outP (VarReadTD hτ code) 1 (tdLeaf T hτ code outP c y) c y := by
  refine ⟨hlen, fun i k l v hk _ hv => ?_⟩
  have hd := hdec i k v hk hv
  cases k with
  | some a => exact hd
  | none =>
      obtain ⟨g, rfl⟩ := hd
      show code g = code (liftLeaf T code outP c y i).1
      have hil : i < (CExpr.occLifts outP 1 c).length := by
        rw [CExpr.length_occLifts]; exact (List.getElem?_eq_some_iff.mp hk).1
      obtain ⟨o, ho⟩ : ∃ o, (CExpr.occLifts outP 1 c)[i]? = some o := ⟨_, List.getElem?_eq_getElem hil⟩
      have hs := (CExpr.occLifts_isSome outP 1 c i o ho).mp hk
      obtain ⟨⟨k', ρ⟩, rfl⟩ := Option.isSome_iff_exists.mp hs
      unfold liftLeaf
      rw [ho]
      simp [hv, Expr.decodePerm_code]

end Leaves

end SymPlGH.Record.Direct
