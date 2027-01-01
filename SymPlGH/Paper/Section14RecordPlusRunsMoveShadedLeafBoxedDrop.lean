module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotBase
public import SymPlGH.Paper.Section14RecordPlusRunsFormJuxtRecord

/-!
# Expressions written after the contents, dropped (Lemma 14.40)

A record `r` whose expressions are those of `r'` with more written after them, the same otherwise, has the same
diagram as `r'` (`Record.sameDiagram_drop`): the contents of the faces lie in `r'`, so they keep their expansions with
markers, and the markers keep their leaves, auxiliary flags and starts. A shared leaf of `r'` is a shared leaf of `r`,
given that a node used as a port by the expressions written after lies above no leaf of the program that the nodes of
the items do not reach.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

/-- **Expressions written after the contents, dropped, keep the diagram** (see the head of the file). -/
theorem sameDiagram_drop {r r' : Record} {es : List ENode} (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (htr : Cat.TransColour)
    (hp : r'.program = r.program) (he : r.exprs = r'.exprs ++ es) (hfaces : r'.faces = r.faces)
    (htrees : r'.trees = r.trees)
    (hB : Backward r'.program) (hT : r'.WellTyped K) (hbelow : ∀ e ∈ r'.exprs, e.NodesBelow r'.program.length)
    (hEB : r'.ExprsBackward) (hcov : Record.Covered Cat K r')
    (hfc : ∀ f, Record.faceContent r' f < r'.exprs.length)
    (hport : ∀ e ∈ es, ∀ p ∈ e.portRoots, ∀ q, ProgReach r.program p q → (∃ c o, r.program.getD q .empty = .letter c o) →
      ∃ x ∈ Record.itemNodes r', ProgReach r'.program x q) :
    Record.SameDiagram Cat K r r' := by
  have hp' : r.program = r'.program ++ [] := by rw [hp, List.append_nil]
  have hcontent : ∀ f, Record.faceContent r' f = Record.faceContent r f := fun f => by
    unfold Record.faceContent; rw [hfaces]
  have htag : ∀ f, Record.nodeTagged Cat K r' (Record.faceContent r' f) =
      Record.nodeTagged Cat K r (Record.faceContent r f) := fun f => by
    rw [← hcontent f]
    exact (nodeTagged_grow_same Cat K hCat hK hB hT hbelow hEB hcov hp.symm ⟨es, he⟩ (hfc f)).symm
  have hcode : ∀ f, ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
      (legOfCode e.2.1).1 < r'.exprs.length := fun f e hme => by
    rw [← htag f] at hme
    exact markers_code_lt htr hcov _ e hme
  have hitems : Record.itemNodes r' = Record.itemNodes r := by
    unfold Record.itemNodes Record.allItems Record.crossingItems Record.readoutItems
    rw [hfaces, htrees]
  refine
    { program := hp
      len := by rw [hfaces]
      tag := htag
      slots := fun f => by
        unfold Record.readingSlots Record.itemLen
        rw [hfaces, hp]
      crossings := by unfold Record.crossingItems; rw [htrees]
      readouts := by unfold Record.readoutItems; rw [htrees]
      invs := by unfold Record.crossingInvs; rw [htrees]
      leaf := fun f _ e hme => (markerLeaf_extends hB hbelow hp' he (hcode f e hme)).symm
      starts := fun f _ e hme => (runStarts_extends hK hB hbelow hp' he (hcode f e hme) _ _).symm
      aux := fun f _ e hme => (markerAux_extends hK hB hbelow hp' he (hcode f e hme)).symm
      shared := fun q ⟨⟨c, o, hl, hbank, hfree⟩, hno⟩ => ⟨⟨c, o, by rw [← hp]; exact hl, hbank, ?_⟩, ?_⟩ }
  · intro x hx hreach
    rw [he, List.flatMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hfree x hx (by rw [hp]; exact hreach)
    · obtain ⟨e, hes, hxe⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, hyq⟩ := hport e hes x hxe q hreach ⟨c, o, by rw [← hp]; exact hl⟩
      exact hno y hy hyq
  · intro x hx hreach
    rw [← hitems] at hx
    exact hno x hx (by rw [hp]; exact hreach)

end Record

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem slCupWrite_prefix (ws : WordProgram) (ps : List ℕ) (pos : ℕ) (x : List ENode × ℕ) :
    ∃ es, (slCupWrite ws ps pos x).1 = x.1 ++ es := ⟨_, rfl⟩

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- The expressions of the cups are written after those of `R`. -/
theorem slCupExprs_prefix : ∃ es, (r.slCupExprs ops R d).1 = R.exprs ++ es := by
  unfold slCupExprs
  simp only [slCupWrite, List.append_assoc]
  exact ⟨_, rfl⟩

/-- **The expressions of the cups dropped keep the runs of the diagram**: from the record after the box with them
(`Record.slRenoded`) to the record after the box (`Record.slBoxRec`). -/
theorem slRenoded_drop_link (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hB : Backward R.program) (hT : (r.slBoxRec ops scale R d N).WellTyped K)
    (hbelow : ∀ e ∈ R.exprs, e.NodesBelow R.program.length) (hEB : (r.slBoxRec ops scale R d N).ExprsBackward)
    (hcov : Record.Covered Cat K (r.slBoxRec ops scale R d N))
    (hfc : ∀ f, Record.faceContent (r.slBoxRec ops scale R d N) f < R.exprs.length)
    (hport : ∀ es, (r.slCupExprs ops R d).1 = R.exprs ++ es → ∀ e ∈ es, ∀ p ∈ e.portRoots, ∀ q,
      ProgReach R.program p q → (∃ c o, R.program.getD q .empty = .letter c o) →
      ∃ x ∈ Record.itemNodes (r.slBoxRec ops scale R d N), ProgReach R.program x q) :
    Record.RunLink Cat K (r.slRenoded ops scale R d N) (r.slBoxRec ops scale R d N) := by
  obtain ⟨es, hes⟩ := slCupExprs_prefix ops r R d
  exact Record.RunLink.same (sameDiagram_drop (es := es) hCat hK htr rfl hes rfl rfl hB hT hbelow hEB hcov hfc
    (hport es hes))

end Record

end SymPlGH.Paper.Section14Record
