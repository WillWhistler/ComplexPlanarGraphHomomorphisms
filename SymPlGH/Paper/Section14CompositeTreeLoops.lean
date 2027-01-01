module

public import SymPlGH.Paper.Section14CompositeTreeCross

/-!
# The loop maps of the subtrees (Section 14.10, Lemma 14.43, 'Trees')

At an equality tensor the equality tensor followed by the loop maps of the two subtrees, the
loop passing the strings of the second and then of the first, is the loop map of the tree (`eqLoop_eqOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

section Loops

variable (d : ℕ → ℕ)

/-- `crossBent_eqOn` with the dual of the string written as any word equal to it. -/
theorem crossBent_eqOn' (A : Letter) (X Xd Yc : Word) (hXd : WordNode.dualWord X = Xd) (R Dv tmc CLc CL : NVal)
    (Q1 Q2 : List ℕ → List ℕ → ℂ)
    (hRs : R.src = A :: X) (hRt : R.tgt = X ++ [A])
    (hRf : ∀ y z v x, Valid d X y → Valid d X z → v < d A.1 → x < d A.1 →
      R.f (y ++ [v]) ([x] ++ z) = Q1 ([v] ++ z.reverse) (y.reverse ++ [x]))
    (hDs : Dv.src = (A.1, !A.2) :: X) (hDt : Dv.tgt = X ++ [(A.1, !A.2)])
    (hDf : ∀ y z v x, Valid d X y → Valid d X z → v < d A.1 → x < d A.1 →
      Dv.f (y ++ [v]) ([x] ++ z) = Q2 (x :: y) (z ++ [v]))
    (hts : tmc.src = [A]) (htt : tmc.tgt = Yc) (hCcs : CLc.src = Yc ++ [A]) (hCct : CLc.tgt = A :: Yc)
    (hCs : CL.src = (X ++ (Yc ++ Xd)) ++ [A]) (hCt : CL.tgt = A :: (X ++ (Yc ++ Xd)))
    (hCf : ∀ x m x' zx zm zx' u c, Valid d X x → Valid d Yc m → Valid d Xd x' → Valid d X zx →
      Valid d Yc zm → Valid d Xd zx' → u < d A.1 → c < d A.1 →
      CL.f (u :: (x ++ (m ++ x'))) ((zx ++ (zm ++ zx')) ++ [c]) =
        ∑ k2 : Fin (d A.1), ∑ k1 : Fin (d A.1),
          Q2 (u :: x) (zx ++ [(k2 : ℕ)]) * CLc.f ((k2 : ℕ) :: m) (zm ++ [(k1 : ℕ)]) * Q1 ((k1 : ℕ) :: x') (zx' ++ [c])) :
    NVal.EqOn d
      (NVal.comp d (NVal.tensor (NVal.idOn [(A.1, !A.2), A, A]) (NVal.cupOf X))
        (NVal.comp d (NVal.tensor (chiV d A R Dv) (NVal.idOn Xd))
          (NVal.tensor (NVal.idOn X) (NVal.tensor
            (bentV d (A.1, !A.2) A (NVal.comp d (NVal.tensor tmc (NVal.idOn [A])) CLc) Yc)
            (NVal.idOn Xd)))))
      (bentV d (A.1, !A.2) A (NVal.comp d (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf X))
          (NVal.comp d (NVal.tensor R (NVal.idOn Xd))
            (NVal.tensor (NVal.idOn X) (NVal.tensor tmc (NVal.idOn Xd))))) (NVal.idOn [A])) CL)
        (X ++ (Yc ++ Xd))) := by
  subst hXd
  exact crossBent_eqOn d A X Yc R Dv tmc CLc CL Q1 Q2 hRs hRt hRf hDs hDt hDf hts htt hCcs hCct hCs hCt hCf

/-- **The loop map at an equality tensor**: the equality tensor beside the loop, the loop map of the first subtree
beside the branch and that of the further subtrees, is the equality tensor followed by the two subtrees, and the loop
passing the strings of both (`CL`, given by its entries). -/
theorem eqLoop_eqOn (A : Letter) (dup rj tj CLr CLt CL : NVal) (Fr Ft : Word) (hds : dup.src = [A])
    (hdt : dup.tgt = [A, A]) (hrs : rj.src = [A]) (hrt : rj.tgt = Fr) (hts : tj.src = [A]) (htt : tj.tgt = Ft)
    (hCrs : CLr.src = Fr ++ [A]) (hCrt : CLr.tgt = A :: Fr) (hCts : CLt.src = Ft ++ [A]) (hCtt : CLt.tgt = A :: Ft)
    (hCs : CL.src = (Fr ++ Ft) ++ [A]) (hCt : CL.tgt = A :: (Fr ++ Ft))
    (hCf : ∀ or ot zr zt u c, Valid d Fr or → Valid d Ft ot → Valid d Fr zr → Valid d Ft zt → u < d A.1 →
      c < d A.1 → CL.f (u :: (or ++ ot)) ((zr ++ zt) ++ [c]) =
        ∑ k : Fin (d A.1), CLr.f (u :: or) (zr ++ [(k : ℕ)]) * CLt.f ((k : ℕ) :: ot) (zt ++ [c])) :
    NVal.EqOn d
      (NVal.comp d (dup.tensor (NVal.idOn [A]))
        (NVal.comp d ((NVal.idOn [A]).tensor (NVal.comp d (NVal.tensor tj (NVal.idOn [A])) CLt))
          ((NVal.comp d (NVal.tensor rj (NVal.idOn [A])) CLr).tensor (NVal.idOn Ft))))
      (NVal.comp d (NVal.tensor (NVal.comp d dup (NVal.tensor rj tj)) (NVal.idOn [A])) CL) := by
  have Lrs : (NVal.comp d (NVal.tensor rj (NVal.idOn [A])) CLr).src = [A, A] := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, hrs]
  have Lrt : (NVal.comp d (NVal.tensor rj (NVal.idOn [A])) CLr).tgt = A :: Fr := by simp [NVal.comp, hCrt]
  have Lts : (NVal.comp d (NVal.tensor tj (NVal.idOn [A])) CLt).src = [A, A] := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, hts]
  have Ltt : (NVal.comp d (NVal.tensor tj (NVal.idOn [A])) CLt).tgt = A :: Ft := by simp [NVal.comp, hCtt]
  refine ⟨by simp [NVal.comp, NVal.tensor, NVal.idOn, hds], by simp [NVal.comp, NVal.tensor, NVal.idOn, hCrt, hCt],
    fun o i ho hi => ?_⟩
  have ho' : Valid d (A :: (Fr ++ Ft)) o := by simpa [NVal.comp, NVal.tensor, NVal.idOn, hCrt] using ho
  have hi' : Valid d [A, A] i := by simpa [NVal.comp, NVal.tensor, NVal.idOn, hds] using hi
  obtain ⟨u, r0, hu, h0, rfl⟩ := List.forall₂_cons_left_iff.mp ho'
  obtain ⟨or, ot, rfl, vor, vot⟩ := valid_split d h0
  obtain ⟨b, r1, hb, h1, rfl⟩ := List.forall₂_cons_left_iff.mp hi'
  obtain ⟨c, r2, hc, h2, rfl⟩ := List.forall₂_cons_left_iff.mp h1
  obtain rfl := List.forall₂_nil_left_iff.mp h2
  rw [eqLoop_f A dup _ _ Fr Ft hds hdt Lrs Lrt Lts Ltt vor vot hc]
  rw [loopV_f d A _ CL (by simp [NVal.comp, NVal.tensor, hds]) (by simp [NVal.comp, NVal.tensor, hCs, hrt, htt]) _ hc]
  rw [show (NVal.comp d dup (rj.tensor tj)).tgt = Fr ++ Ft by simp [NVal.comp, NVal.tensor, hrt, htt], sumOver_app]
  have rhs : ∀ zr zt, Valid d Fr zr → Valid d Ft zt →
      CL.f (u :: (or ++ ot)) (zr ++ zt ++ [c]) * (NVal.comp d dup (rj.tensor tj)).f (zr ++ zt) [b] =
        ∑ p : Fin (d A.1), ∑ s : Fin (d A.1), ∑ k : Fin (d A.1),
          CLr.f (u :: or) (zr ++ [(k : ℕ)]) * rj.f zr [(p : ℕ)] * (CLt.f ((k : ℕ) :: ot) (zt ++ [c]) * tj.f zt [(s : ℕ)]) *
            dup.f [(p : ℕ), (s : ℕ)] [b] := by
    intro zr zt vzr vzt
    have lzr := valid_length vzr
    rw [hCf or ot zr zt u c vor vot vzr vzt hu hc, comp_f_mid d (by simp [NVal.tensor, hdt, hrs, hts])]
    rw [hdt]
    simp only [sumOver, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [NVal.tensor_f, hrt, hrs, List.length_singleton]
    rw [List.take_left' lzr, List.drop_left' lzr]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    ring
  rw [sumOver_congr d Fr fun zr vzr => sumOver_congr d Ft fun zt vzt => rhs zr zt vzr vzt]
  simp only [sumOver_fin_comm d]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
  rw [loopV_f d A rj CLr hrs (by rw [hCrs, hrt]) _ k.isLt, loopV_f d A tj CLt hts (by rw [hCts, htt]) _ hc, hrt, htt]
  rw [← sumOver_mul_right, ← sumOver_mul_right]
  refine sumOver_congr d Fr fun zr _ => ?_
  rw [mul_assoc, ← sumOver_mul_right, ← sumOver_mul_left]
  exact sumOver_congr d Ft fun zt _ => by ring

end Loops

end SymPlGH.Paper.Section14Composite
