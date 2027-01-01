module

public import SymPlGH.Decision.Even.Open.SeedReduction
public import SymPlGH.Decision.Even.Open.EndMarks
public import SymPlGH.Decision.Even.Open.PlaneZero

/-!
# The open moves of the even branch at the cyclic datum

Theorem 42.1 (the reduction is applied at the replica; the zero case of a zero placement is discarded, all
degrees are even and the exterior is white; Euler elimination with the marked vertices protected, Lemma 14.5;
at the end only one or two marked trees remain, joined to old content), and Lemmas 14.8, 14.9 and 14.11 and
Theorem 14.10. The invariant of the open induction is the invariant of the open state with the marks read
once on the outer reading, no tree piece rooted at the second mark with leaves, and fresh names of every letter
(`OpenInv`). With the moves as transitions of states with this invariant, at a certificate with remainders (the region
maps of the certificate) and without them (the scalar region maps), and with the seed maps of the neutral gadgets, the
seed states of `seed_reduction` give the open reduction at every passing certificate, hence the moves of the even
branch at the cyclic datum of Theorem 11.1 (`evenMovesAt_of_moves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-- **The invariant of the open induction**: the invariant of the open state, the marks read once on the outer
reading, no tree piece rooted at the second mark with leaves, and fresh names of every letter. -/
structure OpenInv (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {D : Type} [Fintype D] [DecidableEq D] (st : OState D) :
    Prop where
  inv : StateInv Kt letters decs PM st
  marks : st.MarksOnce
  roots : st.RootsFirst
  supply : Supply st.ltr

/-- **The moves at a certificate with remainders** (for Theorem 42.1): the moves are transitions of the states
with the invariant, for the kit and the region maps of the certificate. -/
def MovesCert : Prop :=
  ∀ {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem),
    OpenTransitions (kitOf s (Cert.layOf s) A (Cert.rolesOf s))
      (OpenInv (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
        (decsOf (Cert.rolesOf s)) (planeOf hv hlits hex ha hD hl hs hok hpos))

/-- **The moves at a certificate without remainders**, for the scalar region maps. -/
def MovesZero : Prop :=
  ∀ {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (h0 : s.nrem = 0),
    OpenTransitions (kitOf s (Cert.layOf s) A (Cert.rolesOf s))
      (OpenInv (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
        (decsOf (Cert.rolesOf s)) (planeZero hv hlits hex ha hs hok h0))

/-- The replica colours of the marks read their coordinates as the digits in base `q`. -/
theorem digits_symm_val {q n Q : ℕ} (hq : q ^ n = Q) (a : Fin Q) (i : Fin n) :
    ((finFunctionFinEquiv.trans (finCongr hq)).symm a i).val = Cert.digit q a.val i := by
  simp [Cert.digit, finFunctionFinEquiv_symm_apply_val]

/-- **The open moves of the even branch from the moves and the seed maps** (Theorem 42.1): at every
passing certificate the seed states read the replica of a nonzero multiple of every neutral table, the moves carry
them to end terms, and the end terms give the moves of the even branch. -/
theorem evenMovesAt_of_moves (hmaps : SeedMapsAt) (hcert : MovesCert) (hzero : MovesZero) :
    Cert.EvenMovesAt Cert.moreQ := by
  intro c l r F B s w hb hd hS hw hv P hm hok hq hn
  have hv' : Cert.evenValid Cert.moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)) s =
      true := hv
  rcases Nat.eq_zero_or_pos s.nrem with h0 | hpos
  · refine evenMoves_of_openReduction_zero hv hok hq h0 _ (Cert.coprime_three_cycAt P hn)
      fun A L hlits hex ha hD hl hs h hP hE => ?_
    have hKL := kitLaws_of_cert (evenValid_moreT_of_moreQ' hv) hlits hex
    exact openReduction_of_seed _ _ hKL.q_ne _ (hzero hv hlits hex ha hs hok h0)
      (fun st hst => st.endRep_of_marks hst.inv hst.marks hst.roots) _ _ _
      (seed_reduction hb hd hS hw rfl hv' P hm hmaps hlits hex _ (couponsPlane_zero hv' hlits hex ha hs hok h0) _
        (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩) hn _ fun a i => digits_symm_val hq a i)
  · refine evenMoves_of_openReduction hv hok hq hpos _ (Cert.coprime_three_cycAt P hn)
      fun A L hlits hex ha hD hl hs h hP hE => ?_
    have hKL := kitLaws_of_cert (evenValid_moreT_of_moreQ' hv) hlits hex
    exact openReduction_of_seed _ _ hKL.q_ne _ (hcert hv hlits hex ha hD hl hs hok hpos)
      (fun st hst => st.endRep_of_marks hst.inv hst.marks hst.roots) _ _ _
      (seed_reduction hb hd hS hw rfl hv' P hm hmaps hlits hex _
        (couponsPlane_cert hv' hlits hex ha hD hl hs hok hpos) _ (fun _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩) hn _
        fun a i => digits_symm_val hq a i)

end SymPlGH.Decision.Even.Open
