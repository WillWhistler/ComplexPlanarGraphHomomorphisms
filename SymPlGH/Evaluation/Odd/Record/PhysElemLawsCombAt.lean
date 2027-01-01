module

public import SymPlGH.Evaluation.Odd.Record.PhysCornerAt
public import SymPlGH.Evaluation.Odd.Record.CombStaticBoundsAt

/-!
# The element laws of the comb of the physical static data at a member

Lemma 15.24 (the passage coefficients, the return to columns, the faithful action), Lemma 15.17.

For the static data `combStaticAt` of a family of members, with the actions `sXs` and the passage coefficients `sPi`
of a family of letter elements whose members below the frame counts are the frames:

* `PhaseFamily.combStaticAt_shape`: **every join has one scheme per static key and one vector scheme per vector**, and
  its test codes and Gram code index static keys (the field `shape` of the element laws);
* `PhaseWire.elemLaws_combStaticAt`: **the element laws of the comb** (`ElemLaws`), from the open-end laws at the
  reading member (split, projected actions, first letter, faithfulness), the corner rule of the passage coefficients
  for every actual state carried past the restricted passages, the corner elements of the class corners, live pieces
  at every member, and the receiver rule of the passage coefficients.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseFamily

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The shape of the static data of the joins of a comb** (the field `shape` of the element laws): one scheme per
static key and one vector scheme per vector of the node, the test codes and the Gram code among the static keys. -/
theorem combStaticAt_shape (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hlive : F.LivePropagates)
    (hAL : ∀ i, (F.F i).ActionLaws) (labs : List (List (ℕ × ℕ))) (N : ℕ) (i₀ : F.ι) (code : Cl → ℕ)
    (hcode : Function.Injective code) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) :
    let St := combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs N i₀ code hcode
    (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))).length =
        (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ∧
      (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))).length =
        (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ∧
      (∀ q ∈ St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)),
        q < (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length) ∧
      St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) <
        (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length := by
  intro St
  have hlen : (Wa.combKeysAt F i₀ (pfx a (k + 2))).length = A.codeCount (k + 2) := by
    rw [PhaseWire.length_combKeysAt, length_pfx]
  refine ⟨?_, (V.combVsch_splits labs N (pfx a (k + 1)) (a (k + 1))).1, fun q hq => ?_, ?_⟩
  · show (A.schOf (pfx a (k + 1)).length 1).length = (Wa.combKeysAt F i₀ (pfx a (k + 2))).length
    rw [PhaseAction.length_schOf, length_pfx, hlen]
  · show q < (Wa.combKeysAt F i₀ (pfx a (k + 2))).length
    unfold PhaseWire.combKeysAt
    rw [V.length_castOps]
    refine PhaseWire.testCodesOf_lt_keysAt i₀ (ITree.combTree (pfx a (k + 2)))
      (VerificationData.classCodes (clsPfx cl a (k + 2)) code) ?_
    rw [ITree.word_combTree]
    exact hq
  · show 0 < (Wa.combKeysAt F i₀ (pfx a (k + 2))).length
    rw [hlen]
    exact PhaseAction.codeCount_pos (k + 2)

end PhaseFamily

namespace PhaseWire

open VerShared (opCoords classAverageOp chainOn)

variable {V : VerShared R laws} {A : PhaseAction V} {Wa : PhaseWire A} {F : PhaseFamily A}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The element laws of the comb of the physical static data** (Lemmas 15.17 and 15.24): for the static data
`combStaticAt` with the actions `sXs`
and the passage coefficients `sPi` of a family `xs` of open-end letter elements whose members below the frame counts
are the frames, read at a member `i₀` with the open-end laws, every piece live at every member, every actual state of
`i₀` carried past the restricted passages of the letters (the corner rule), and the receiver rule of the passage
coefficients `hrec`: the element laws hold for every class function refining the letters and the corner projections
of its class averages. -/
theorem elemLaws_combStaticAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) {i₀ : F.ι} (hO : Wa.OpenEndLaws F i₀)
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (hxs : ∀ b g, A.IsOE [b] (xs b g))
    (hframe : ∀ b (k : Fin d) t, PhaseComp.frameIdx A d b k = some t → xs b k = A.frameAt b t)
    (hdF : ∀ b, PhaseComp.nwFrameCount A b ≤ d) (hLive : ∀ i p, (F.F i).Live p)
    (hnat : ∀ (U : List (Fin V.pieces)) (a : Fin V.pieces) (D : (F.F i₀).NMor [] U),
      ocomp laws (otensor laws (A.act U D.1) (oid laws (A.nw [a]))) (Wa.rpass U [a]) =
        ocomp laws (Wa.rpass U [a]) (otensor laws (oid laws (A.nw [a])) (A.act U D.1)))
    (labs : List (List (ℕ × ℕ))) (N : ℕ) (code : Cl → ℕ) (hcode : Function.Injective code)
    {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} (hcl : ∀ i j, cl i = cl j → a i = a j)
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)}
    (hD : ∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k)))
    (hrec : ∀ (P : List (Fin V.pieces)) (b a' : Fin V.pieces) (k'' k₀ : Fin d) X₁ X₂, R.RightLinVec laws X₁ →
      R.RightLinVec laws X₂ →
      renew laws ((P ++ [b]).map V.base) (Wa.sPi xs (P ++ [b]) a' k'' k₀ * chainOn P [b] X₁ X₂) =
        ∑ k', chainOn P [b] (renew laws (P.map V.base) (Wa.sPi xs P a' k' k₀ * X₁))
          (renew laws ([b].map V.base) (Wa.sPi xs [b] a' k'' k' * X₂))) :
    ElemLaws Wa (PhaseFamily.combStaticAt Wa F (Wa.sXs (d := d) xs) (Wa.sPi (d := d) xs) hA hF hW hC hlive hAL labs N
      i₀ code hcode) a cl Dn xs where
  hcl := hcl
  hD := hD
  hA := hA
  hF := hF
  hAL := hAL
  hW := hW
  liveP _ p _ := hLive i₀ p
  trm _ hs := PhaseFamily.trm_eq_some_nextMember hs
  live _ p _ := hLive _ p
  shape k := PhaseFamily.combStaticAt_shape Wa F (Wa.sXs (d := d) xs) (Wa.sPi (d := d) xs) hA hF hW hC hlive hAL labs
    N i₀ code hcode a cl k
  split _ _ g hy hyc X₁ X₂ h₁ _ hs := sAct_sTen_chainOn_fin Wa hA hW hO xs hframe hdF hs hy hyc g (hxs _ g) X₁ h₁ X₂
  rightLin _ _ g hy v hv := sAct_rightLinVec hO _ _ (PhaseAction.isOE_sTen hA hy (hxs _ g)) v hv
  receiver k := hrec (pfx a (k + 1)) (a (k + 1))
  corner k a' k' k'' v _ hDv := Wa.stateMat_renew_sPi hA xs hxs (Dn k) (fun a'' => hnat (pfx a k) a'' (Dn k)) a' k'
    k'' v hDv
  proj k g _ hy := sAct_projTen Wa hA hW hO (K := pfx a k) (b := a k) (Dn (k + 1)) (hxs (a k) g) hy
  leaf g := sAct_leaf Wa hA hW (Dn 0) (PhaseComp.cornerNil_eq_id (clsPfx cl a 0) (Dn 0) (hD 0)) (Dn 1) (hxs (a 0) g)
  isOE_xs := hxs
  corner_one k _ := PhaseComp.cornerEl_corner_self hA (fun p _ => hLive i₀ p) (clsPfx cl a k)
    (clsPfx_refines cl a hcl k) (Dn k) (hD k)
  cornerT k g _ hy _ := PhaseComp.cornerEl_projTen hA (fun p _ => hLive i₀ p) (Dn (k + 1))
    (congrArg Subtype.val (PhaseComp.wordProd_corner_self (fun p _ => hLive i₀ p) (clsPfx cl a (k + 1))
      (clsPfx_refines cl a hcl (k + 1)) (Dn (k + 1)) (hD (k + 1)))) (hxs _ g) hy
  faith k y hg hy hX := eq_zero_of_cornerEl Wa hA hW hO (hAL i₀) (fun p _ => hLive i₀ p) (clsPfx cl a k)
    (clsPfx_refines cl a hcl k) (Dn k) (hD k) y hg hy hX

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
