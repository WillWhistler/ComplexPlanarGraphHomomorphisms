module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarFlat
public import SymPlGH.Paper.Section14PlusDiscFamilyVarEntries
public import SymPlGH.Paper.Section14PlusDiscFamilyVarIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyVarAtSpec
public import SymPlGH.Paper.Section14PlusDiscFamilyLamRun
public import SymPlGH.Paper.Section14PlusNarrowRun

/-!
# The indices of variables in a local tensor in its port

Look up the prefix sum by position in the unpruned family. This counts
variables of all previous local tensors in the order of the closed text.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

local notation "K₀" => plusKinds Cat ws
local notation "F₀" => flatten Cat ws

/-- Both the compressed address and the local count at every position of the family. -/
theorem varPosition_disc {d : Disc Letter (Section14Composite.Piece P)} (hv : d.Valid K₀)
    (hs : Section14Composite.AtomShapes Cat ws (d.term K₀)) {e : VarSite P} (hm : e ∈ d.family) :
    VarsAt (F₀ (e.1.term K₀)) (F₀ (d.term K₀)) e.2 (entryVarBase (entryVarCounts d.family) e.2) ∧
    entryVarCount (entryVarCounts d.family) e.2 = siteVarWeight e := by
  have hf := varSites_disc Cat ws d hv hs
  have hn := nodup_discPrunedFamily (fun _ => false) d
  rw [discPrunedFamily_nopr] at hf hn
  obtain ⟨a, b, hab, h⟩ := hf e hm
  rw [hab, List.map_append, List.map_cons, List.nodup_append] at hn
  have hp : e.2 ∉ (entryVarCounts a).map Prod.fst := by
    rw [entryVarCounts, List.map_map]
    exact fun hg => hn.2.2 _ hg _ List.mem_cons_self rfl
  have hcs : entryVarCounts d.family =
      entryVarCounts a ++ (e.2, siteVarWeight e) :: entryVarCounts b := by
    rw [hab, entryVarCounts, List.map_append, List.map_cons]
    rfl
  rw [hcs, entryVarCount_append _ _ _ _ hp, entryVarBase_append _ _ _ _ hp]
  rw [Nat.zero_add] at h
  refine ⟨?_, rfl⟩
  rw [entryVarCounts, List.map_map]
  exact h

variable {d : Disc Letter (Section14Composite.Piece P)} {u : Word} {l : Term Letter (Section14Composite.Piece P)} {b : Body Letter (Section14Composite.Piece P)} {p : List Step}

theorem varPosition_local (hv : d.Valid K₀) (hs : Section14Composite.AtomShapes Cat ws (d.term K₀))
    (hm : (.local u (some l) b, p) ∈ d.family) :
    VarsAt (F₀ l) (F₀ (d.term K₀)) (p ++ [.compL]) (entryVarBase (entryVarCounts d.family) p) ∧
    entryVarCount (entryVarCounts d.family) p = (CExpr.varKinds (F₀ l)).length := by
  have h0 := varPosition_disc Cat ws hv hs (e := (.local u (some l) b, p)) hm
  have hsub := (Disc.family_sub (plusKinds Cat ws) d hv (.local u (some l) b, p) hm).1
  have hl : Section14Composite.AtomShapes Cat ws l := by
    rw [atomShapes_iff] at hs ⊢
    exact ⟨fun a hm => hs.1 a (Term.sub_parts _ _ _ hsub a (by simp [Disc.term, Term.parts, hm])),
      fun w hw => hs.2 w (Term.sub_idents _ _ _ hsub w (by simp [Disc.term, Term.idents, hw]))⟩
  rw [varCount_term Cat ws l hl]
  refine ⟨?_, h0.2⟩
  rw [← Nat.add_zero (entryVarBase _ _)]
  exact h0.1.descend (q := [.compL]) (.compL .here)

/-- The variable indices of the local tensor are precisely the indices selected
by the prefix totals at the disc. This applies even if its neighbours have long fronts. -/
theorem entryVarIds_local (hv : d.Valid K₀) (hs : Section14Composite.AtomShapes Cat ws (d.term K₀))
    (hm : (.local u (some l) b, p) ∈ d.family)
    {X : CompressedExpansion P.R.signature} {s t : List (Fin P.R.letters)} {E : Expr P.R.signature s t}
    {ps : List ℕ} (hE : CExpr.expandVars X (Cat.plusProgram ws) (F₀ (d.term K₀)) = some (⟨s, t, E⟩, ps))
    (j : Fin ps.length) :
    j.val ∈ entryVarIds (entryVarCounts d.family) p ↔
      offAt E (p ++ [.compL]) ≤ ps.get j ∧
      ps.get j < offAt E (p ++ [.compL]) + subArity E (p ++ [.compL]) := by
  obtain ⟨hp, hc⟩ := varPosition_local Cat ws hv hs hm
  rw [entryVarIds, hc]
  exact (hp.spec hE j).symm


end SymPlGH.Paper.Section14Record
