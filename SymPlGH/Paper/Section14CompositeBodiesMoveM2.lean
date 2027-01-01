module

public import SymPlGH.Paper.Section14CompositeBodiesStages
public import SymPlGH.Paper.Section14CompositeSourcesMoveM2
public import SymPlGH.Paper.Section14RecordMoveM2InvRunForms

/-!
# The constructions (C1) at the contraction (Lemma 14.8 on records; Section 14.10, Lemma 14.43, 'A port is bounded')

The contraction (`m2Op`) rotates the content of a face (`m2RotStage`), appends the cups of the pieces with the map of
the new stored form the last cup placed in the old map (`m2Core`), and closes (`m2CloseStage`). None of its nodes is
critical, and the maps of the new forms are rotations, placed cups and closings, so the contraction grows the record
for the constructions (`bGrow_m2Op`) and checks them (`m2_moveSpecBodies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}

/-- **The contraction with its cups grows the record.** -/
theorem bGrow_m2Core {r r' : Record} {d : ℕ} (h : m2Core r d = some r') : Record.BGrow Cat leg K Dc Bc Lc c r r' := by
  have hx := m2Core_extends h
  have hn := m2Core_exprs h
  have hn' : r'.exprs = r.exprs ++ (cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d)
      r.exprs.length ++ cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d)
        (r.exprs.length + (r.m2Pn d).length)) := by rw [hn, List.append_assoc]
  refine ⟨hx, formShape_of_forms hx fun g hg => ?_, fun Rf hR _ => bCritOK_of_none hn' hR fun e he => ?_⟩
  · by_cases hpn : r.m2Pn d = []
    · rw [m2Core_forms h, if_pos hpn] at hg; exact Or.inl hg
    rcases m2Core_mem_forms h hpn g hg with ⟨h1, -⟩ | rfl
    · exact Or.inl h1
    · right
      have hL : 0 < (r.m2Pn d).length := List.length_pos_iff.mpr hpn
      have hk : (r.m2Pn d).length - 1 < (cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d)
          (r.exprs.length + (r.m2Pn d).length)).length := by rw [length_cupChain]; omega
      have e1 : r'.exprs[r.exprs.length + (r.m2Pn d).length + ((r.m2Pn d).length - 1)]? =
          some ((cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d)
            (r.exprs.length + (r.m2Pn d).length))[(r.m2Pn d).length - 1]'hk) := by
        rw [hn, List.getElem?_append_right (by simp [length_cupChain] <;> omega)]
        simp only [List.length_append, length_cupChain]
        rw [show r.exprs.length + (r.m2Pn d).length + ((r.m2Pn d).length - 1) - (r.exprs.length + (r.m2Pn d).length)
          = (r.m2Pn d).length - 1 by omega]
        exact List.getElem?_eq_getElem hk
      rw [getElem_cupChain] at e1
      exact .one e1 trivial
  · simp only [List.mem_append] at he
    rcases he with he | he
    · exact cupChain_not_bcritical _ _ _ _ _ e he
    · exact cupChain_not_bcritical _ _ _ _ _ e he

/-- **The closing of the cups grows the record.** -/
theorem bGrow_m2CloseStage (dead : Bool) (top pos y : ℕ) (s : Record) :
    Record.BGrow Cat leg K Dc Bc Lc c s (m2CloseStage dead top pos y s) := by
  unfold m2CloseStage
  split
  · set fm := (s.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩
    set s' : Record := { s with
      program := s.program ++ [.dual y]
      exprs := s.exprs ++ [.close fm.map pos s.program.length, .close top pos s.program.length]
      faces := s.faces.map fun f => if f.2.2 = top then (f.1, f.2.1, s.exprs.length + 1) else f
      forms := s.forms.map fun g => if g.node = top then ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ else g }
    have hn : s'.exprs = s.exprs ++ [.close fm.map pos s.program.length, .close top pos s.program.length] := rfl
    have hx : s.Extends s' := ⟨⟨_, rfl⟩, ⟨_, hn⟩⟩
    refine ⟨hx, formShape_of_forms hx fun g hg => ?_, fun Rf hR _ => bCritOK_of_none hn hR fun e he => ?_⟩
    · simp only [s', List.mem_map] at hg
      obtain ⟨h, hh, rfl⟩ := hg
      split_ifs
      · have a0 := at_new hn (extends_refl s') (i := 0) (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at a0
        exact Or.inr (.one a0 trivial)
      · exact Or.inl hh
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> simp [ENode.BCritical]
  · exact Record.BGrow.refl s

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The contraction grows the record.** -/
theorem bGrow_m2Op (ops : KitFormOps K Kt letters bank Gen) {r r' : Record} {d : ℕ} (hI : RunInv K r)
    (h : m2Op ops r d = some r') : Record.BGrow Cat leg K Dc Bc Lc c r r' := by
  unfold m2Op at h
  dsimp only at h
  rcases hc : m2Core (m2RotStage ops r d) d with _ | r₂
  · rw [hc] at h; exact absurd h (by simp)
  rw [hc, Option.map_some, Option.some.injEq] at h
  subst h
  have g₁ : Record.BGrow Cat leg K Dc Bc Lc c r (m2RotStage ops r d) := by
    unfold m2RotStage
    split
    · refine (bGrow_of_same (s := r) (s' := ({ r with program := (r.m2RotDual d).2 } : Record)) ?_ rfl rfl).trans
        (bGrow_rotFace ops _ _ _ _)
      exact (pushAll_spec hI.backward _ fun x hx => by
        simp only [List.mem_map, List.mem_reverse] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact m2RotItems_below hI y hy).1
    · exact Record.BGrow.refl r
  exact g₁.trans ((bGrow_m2Core hc).trans (bGrow_m2CloseStage _ _ _ _ _))

section Move

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} (D : FramedProductData Pr R) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move that grows the record checks the constructions.** -/
theorem moveSpecBodies_of_bGrow {kind : MoveKind} {op : Record → ℕ → Option Record}
    (hg : ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
      op r d = some r' → Record.BGrow Cat leg K Dc Bc Lc c r r') :
    MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c kind op := by
  intro x r r' d hH ha _ hop
  have g := hg x r r' d hH ha hop
  exact ⟨g.ext, g.forms, fun Rf hR hF => g.step Rf hR hF⟩

/-- **The contraction checks the constructions (C1)** (Lemma 14.8 on records). -/
theorem m2_moveSpecBodies (ops : KitFormOps K Kt letters bank Gen) :
    MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c .contraction (m2Op ops) :=
  moveSpecBodies_of_bGrow D decs PM fun _ _ _ _ hH _ hop => bGrow_m2Op ops hH.1 hop

end Move

end SymPlGH.Paper.Section14Composite
