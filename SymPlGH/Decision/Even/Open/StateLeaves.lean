module

public import SymPlGH.Decision.Even.Open.StatePass
public import SymPlGH.Decision.Even.Open.EndClosed
public import SymPlGH.Decision.Even.Open.GrownOpp

/-!
# The leaves of a host interval pass the corners

Lemma 14.7 (for an own leaf this is the own equation, for an opposite leaf one uses `T = T̃ s₁*` and its
opposite equation, and for a product the first equality is applied twice) with the own and opposite equations
of the decoders checked by the certificate (Section 42): a fringe tree of a state, and the root tree of a
vertex of degree two, is a strand tree without marks whose strips carry old words of the listed letters and
whose decoders are listed. So it has the own
square of its shore (`StrandTree.ownSquare`) and the opposite square of the other shore (`StrandTree.oppSquareL`,
`StrandTree.oppSquareR`) by the laws of the kit, and every host interval of such trees passes the corners of either
shore (`leavesPass_of_ok`, `StateInv.leaves_pass`). Hence M2 (`OState.value_m2Next`) and the pass of a corner
(`OState.value_passNext_laws`, `StateInv.passCorner`) keep the value of the state with no further hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### Trees as strand trees -/

section Strand

variable {K : StrandKit} {letters : List ℕ}

mutual
/-- A well formed tree with listed decoders uses only old words of the listed letters and the listed decoders. -/
theorem CTree.uses_toStrand (dl : List ℕ) : ∀ t : CTree, t.WF K letters → t.DecsIn dl → t.toStrand.Uses letters dl
  | .copy cs, hw, hd => CForest.uses_toStrand dl cs hw hd
  | .strip _ _ _ c, hw, hd => ⟨hw.2.2.1, CTree.uses_toStrand dl c hw.2.2.2 hd⟩
  | .decoder _ _, _, hd => hd
  | .leaf _, _, _ => trivial

/-- A well formed forest with listed decoders uses only old words of the listed letters and the listed decoders. -/
theorem CForest.uses_toStrand (dl : List ℕ) : ∀ cs : CForest, cs.WF K letters → cs.DecsIn dl →
    cs.toStrand.Uses letters dl
  | .nil, _, _ => trivial
  | .cons t rest, hw, hd => ⟨CTree.uses_toStrand dl t hw.1 hd.1, CForest.uses_toStrand dl rest hw.2 hd.2⟩
end

mutual
/-- The strip words of a well formed tree satisfy every property of the words of the listed letters. -/
theorem CTree.stripsIn_toStrand (good : Word → Prop) (hg : ∀ W, MagicBlocks.OnWord letters W → good W) :
    ∀ t : CTree, t.WF K letters → t.toStrand.StripsIn good
  | .copy cs, hw => CForest.stripsIn_toStrand good hg cs hw
  | .strip W _ _ c, hw => ⟨hg W hw.2.2.1, CTree.stripsIn_toStrand good hg c hw.2.2.2⟩
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

/-- The strip words of a well formed forest satisfy every property of the words of the listed letters. -/
theorem CForest.stripsIn_toStrand (good : Word → Prop) (hg : ∀ W, MagicBlocks.OnWord letters W → good W) :
    ∀ cs : CForest, cs.WF K letters → cs.toStrand.StripsIn good
  | .nil, _ => trivial
  | .cons t rest, hw => ⟨CTree.stripsIn_toStrand good hg t hw.1, CForest.stripsIn_toStrand good hg rest hw.2⟩
end

end Strand

/-! ### Host intervals pass the corners -/

section Pass

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}

/-- **A host interval passes the corners of either shore** (for Lemma 14.8): every tree of the interval, without
leaves, well formed on the listed letters and with the listed decoders of its shore, has the own square of its shore
and the opposite square of the other shore by the laws of the kit. -/
theorem leavesPass_of_ok (laws : KitLaws Kt letters decs) (s : Bool) (Fz : List (Bool × CTree))
    (h : ∀ f ∈ Fz, f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧ f.2.DecsIn (decs f.1)) :
    LeavesPass (H := Kt.H) s Kt.dim (Kt.pass s) (Fz.map (toFringe Kt)) := by
  have own : ∀ (s' : Bool) (t : CTree), t.leaves = [] → t.WF (Kt.strand s') letters → t.DecsIn (decs s') →
      OwnSquare Kt.q Kt.dim (Kt.pass s') (t.word (Kt.strand s'))
        (fun x z => t.toStrand.val (Kt.strand s') x 0 z) := by
    intro s' t hl hw hd
    rw [← CTree.word_toStrand]
    exact StrandTree.ownSquare (Kt.strand s') (laws.magic s') (laws.mate s') (laws.decOwn s') t.toStrand
      (CTree.marks_toStrand t hl) (CTree.uses_toStrand _ t hw hd)
  cases s
  · show LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) (Fz.map (toFringe Kt))
    intro F hF
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF
    obtain ⟨hl, hw, hd⟩ := h f hf
    obtain ⟨s', t⟩ := f
    cases s'
    · exact own false t hl hw hd
    · show OppSquareR Kt.q Kt.H Kt.dim (Kt.pass false) (t.word (Kt.strand true))
        (fun x z => t.toStrand.val (Kt.strand true) x 0 z)
      rw [← CTree.word_toStrand]
      exact StrandTree.oppSquareR (Kt.strand true) laws.hadamard (laws.magic false) (laws.mate false)
        laws.decOppR t.toStrand (CTree.marks_toStrand t hl) (CTree.uses_toStrand _ t hw hd)
        (CTree.stripsIn_toStrand _ (fun W hW => laws.cube W hW) t hw)
  · show LeavesPassQ (H := Kt.H) Kt.dim (Kt.pass true) (Fz.map (toFringe Kt))
    intro F hF
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF
    obtain ⟨hl, hw, hd⟩ := h f hf
    obtain ⟨s', t⟩ := f
    cases s'
    · show OppSquareL Kt.q Kt.H Kt.dim (Kt.pass true) (t.word (Kt.strand false))
        (fun x z => t.toStrand.val (Kt.strand false) x 0 z)
      rw [← CTree.word_toStrand]
      exact StrandTree.oppSquareL (Kt.strand false) laws.hadamard (laws.magic true) (laws.mate true)
        laws.decOppL t.toStrand (CTree.marks_toStrand t hl) (CTree.uses_toStrand _ t hw hd)
        (CTree.stripsIn_toStrand _ (fun W hW => laws.cube W hW) t hw)
    · exact own true t hl hw hd

variable {D : Type} [Fintype D] [DecidableEq D] {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The fringes of every edge of a state pass the corners of either shore.** -/
theorem StateInv.leaves_pass (laws : KitLaws Kt letters decs) (s : Bool) (e : D) :
    LeavesPass (H := Kt.H) s Kt.dim (Kt.pass s) ((st.fringes e).map (toFringe Kt)) :=
  leavesPass_of_ok laws s _ fun f hf =>
    ⟨(inv.fringe_ok e f hf).1, (inv.fringe_ok e f hf).2.1, (inv.fringe_ok e f hf).2.2.2⟩

end Pass

/-! ### M2 and the pass keep the value -/

section Value

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ} {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **M2 keeps the value of the state** (Lemma 14.8), for a state in the normal form for M2 at `d` with
names for the move. -/
theorem OState.value_m2Next {d : D} (move : M2At st.S st.markedP d) (hd : st.black d = true)
    (normal : M2Normal st d) {yf ys : List ℕ} (fresh : M2Fresh Kt st d yf ys) (laws : KitLaws Kt letters decs)
    (m₁ m₂ : ℕ) : (st.m2Next Kt d move yf ys).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  have ok := m2_interval_ok inv move hd normal
  rw [OState.m2Next, OState.onCut_value _ _ _ Kt rfl rfl]
  exact ((m2Step inv move hd normal yf ys fresh).value_eq laws.hadamard laws.q_ne
    (fun f hf => ⟨(ok f hf).1, (ok f hf).2.1⟩)
    (leavesPass_of_ok laws _ _ fun f hf => ⟨(ok f hf).1, (ok f hf).2.1, (ok f hf).2.2.2⟩) m₁ m₂).symm

variable {pre post : List (VRec D)} {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} {yf ys : List ℕ}

include inv in
/-- **The pass of a black corner from any state** (Theorem 14.10): for a black corner `r` of a vertex other than its
root, with `right r ≠ left r` and no face of one edge at `left r`, names for the pass exist in the normal form for the
pass at `r`, and the pass keeps the invariant and the value. -/
theorem StateInv.passCorner (laws : KitLaws Kt letters decs) (hf : Supply st.ltr)
    (hv : st.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post) (hr : r ∈ ds) (hbr : st.black r = true)
    (hne : st.S.right r ≠ st.S.left r) (hloop : st.S.left (st.S.left r) ≠ st.S.right (st.S.left r)) :
    ∃ yf ys, PassData Kt (st.passNorm r) pre post v₀ ds T₀ r yf ys ∧
      StateInv Kt letters decs PM ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys) ∧
      ∀ m₁ m₂ : ℕ, ((st.passNorm r).passNext Kt pre post v₀ ds T₀ r yf ys).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  obtain ⟨yf, ys, dat, inv', hval⟩ := inv.exists_pass laws hf hv hr hbr hne hloop
  exact ⟨yf, ys, dat, inv', hval (inv.leaves_pass laws _ _)⟩

end Value

end SymPlGH.Decision.Even.Open
