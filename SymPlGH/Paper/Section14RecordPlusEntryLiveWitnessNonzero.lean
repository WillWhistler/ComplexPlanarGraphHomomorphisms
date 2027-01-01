module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveWitness

@[expose] public section

attribute [local simp] Function.swap

/-!
# A nonzero lifted record witnesses positions (Section 14.10, Lemmas 14.46 and 14.47;
Lemma 14.37)

The lifted term of a closed expression is the left extension of its value at the unit, which is a product of the
values of its nodes. Reading it between selections of the positions at the interfaces, one nonzero projected block at a
time: a composite is the sum over the selections between its arms, so a nonzero block has a nonzero block of each arm
at one selection; a tensor product is killed by a selection of its output on which one arm is killed
(`selAtL_unitL_tensor_eq_zero`); a leaf other than an occurrence is killed off its compatible inputs and off its
carried outputs. So a labelling consistent at a lift with a nonzero lifted record witnesses positions at every
interface (`posWit_of_liftRecord`). No condition is asked of the occurrences: their outputs are free.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.LiftedLetters
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Tensor

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {laws : RT.Laws}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}

/-- **A tensor product is killed by a block on which one of its arms is killed**: the
first arm between its part of the output selection and its part of the input selection moved by the top label of the
second arm, the second arm between the rest (`tensorConjAt_sel` with the complementary selection of the output beside
the killed arm). -/
theorem selAtL_unitL_tensor_eq_zero (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T R₀.readerCount hreaders) (ρ : H) {u v u' v' : List (Fin R₀.letters)}
    (f : Expr R₀.signature u v) (g : Expr R₀.signature u' v')
    (ℓ : Expr.Labels RT.Perms R₀.readerCount (Expr.tensor f g))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (Expr.tensor f g) ℓ)
    (p p' r : ℕ → ℕ)
    (h : T.selAtL laws v (leftLift T.σ v (leftLift T.σ v' ρ)) r *
          (T.unitL laws mat A R₀.readerCount hreaders (leftLift T.σ v' ρ) f ℓ.2.1 *
            T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
              (RT.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p)) = 0 ∨
        T.selAtL laws v' (leftLift T.σ v' ρ) (fun k => r (k + v.length)) *
          (T.unitL laws mat A R₀.readerCount hreaders ρ g ℓ.2.2 * T.selAtL laws u' (leftLift T.σ u' ρ) p') = 0) :
    T.selAtL laws (v ++ v') (leftLift T.σ (v ++ v') ρ) r *
      (T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.tensor f g) ℓ *
        T.selAtL laws (u ++ u') (leftLift T.σ (u ++ u') ρ) (RT.appendPos (T.word u (leftLift T.σ (u ++ u') ρ)) p p'))
      = 0 := by
  have hAu : RT.adj (A (nodeTwist T.σ u' v' ρ)) * A (nodeTwist T.σ u' v' ρ) = 1 := hA.adj_mul _
  have hrel := wordPassageAt_twist hT hA u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ))
    (Expr.top g ℓ.2.2)
  rw [arm_twist] at hrel
  have hconj := T.selAtL_twist hA hT hR (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) u (leftLift T.σ (u ++ u') ρ)
    (leftLift T.σ u (leftLift T.σ v' ρ)) (arm_twist T.σ u v' u' ρ) p
  have hu : wordPerm T.σ u * leftLift T.σ (u ++ u') ρ = leftLift T.σ u' ρ := wordPerm_mul_leftLift_append T.σ u u' ρ
  have hv : wordPerm T.σ v * leftLift T.σ (v ++ v') ρ = leftLift T.σ v' ρ := wordPerm_mul_leftLift_append T.σ v v' ρ
  have hlv : (T.word v (leftLift T.σ (v ++ v') ρ)).length = v.length := T.length_word v _
  have hsplit : RT.appendPos (T.word v (leftLift T.σ (v ++ v') ρ)) r (fun k => r (k + v.length)) = r := by
    funext k
    unfold RecordDatum.appendPos
    rw [hlv]
    split_ifs with hk
    · rfl
    · show r (k - v.length + v.length) = r k
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]
  have hsel := T.selAtL_append laws v v' (leftLift T.σ (v ++ v') ρ) r (fun k => r (k + v.length))
  rw [hsplit] at hsel
  rw [hsel, T.unitL_tensor hA hT ρ f g ℓ hc, T.selAtL_append laws, hu, hv, leftLift_append T.σ v v' ρ,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  suffices hz : firstOn (T.selAtL laws v (leftLift T.σ v (leftLift T.σ v' ρ)) r) (WordIdx T.dim v') *
      passOn (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
        (T.selAtL laws v' (leftLift T.σ v' ρ) (fun k => r (k + v.length))) *
      (tensorConjAt (RT.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
          (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
          (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => RT.conjResolution (A t) g)
            R₀.readerCount (T.liftedReader R₀.readerCount hreaders) (leftLift T.σ v' ρ) f ℓ.2.1)
          (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => RT.conjResolution (A t) g)
            R₀.readerCount (T.liftedReader R₀.readerCount hreaders) ρ g ℓ.2.2) *
        (firstOn (T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p) (WordIdx T.dim u') *
          passOn (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
            (T.selAtL laws u' (leftLift T.σ u' ρ) p'))) = 0 by
    rw [hz]
    ext i j
    simp
  have hψ₁ : RT.slotAction (Expr.top g ℓ.2.2) * A (nodeTwist T.σ u' v' ρ) *
      (RT.adj (A (nodeTwist T.σ u' v' ρ)) * RT.slotAction (Expr.top g ℓ.2.2)⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A _), hA.mul_adj, Matrix.one_mul, ← laws.slotAction_mul,
      mul_inv_cancel, laws.slotAction_one]
  have hψ₂ : RT.adj (A (nodeTwist T.σ u' v' ρ)) * RT.slotAction (Expr.top g ℓ.2.2)⁻¹ *
      (RT.slotAction (Expr.top g ℓ.2.2) * A (nodeTwist T.σ u' v' ρ)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (RT.slotAction _), ← laws.slotAction_mul, inv_mul_cancel,
      laws.slotAction_one, Matrix.one_mul, hAu]
  rcases h with hz₁ | hz₂
  · -- a letter of the first output word: the first map kills the selection
    have key := RT.tensorConjAt_sel laws (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
      (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
      (RT.mulHom_mul (RT.slotAction_mul_eq laws _) (hA.mul_hom _))
      (ψ := RT.adj (A (nodeTwist T.σ u' v' ρ)) * RT.slotAction (Expr.top g ℓ.2.2)⁻¹) hψ₁ hψ₂ hrel
      (Ts := T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p)
      (Ths := T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
        (RT.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p))
      (Tq := 1 - T.selAtL laws v (leftLift T.σ v (leftLift T.σ v' ρ)) r)
      (St := T.selAtL laws u' (leftLift T.σ u' ρ) p') (Sq := 1)
      (T.selAtL_rightLin laws u _ p) (T.selAtL_rightLin laws u _ _) hconj
      (T.unitL_rightLin (laws := laws) (mat := mat) (readers := R₀.readerCount) (hreaders := hreaders) hA
        (leftLift T.σ v' ρ) f ℓ.2.1)
      (T.unitL_twistedBy (laws := laws) (mat := mat) (readers := R₀.readerCount) (hreaders := hreaders) hA ρ g ℓ.2.2)
      (fun x => by rw [Matrix.mul_one, Matrix.one_mul])
      (by rw [Matrix.sub_mul, Matrix.one_mul]; erw [hz₁]; rw [sub_zero])
      (by rw [Matrix.one_mul])
    rw [passOn_one, Matrix.mul_one, firstOn_sub', firstOn_one', Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at key
    rw [RT.firstOn_passOn_comm _ (T.selAtL_rightLin laws v _ r) (fun x => T.selAtL_leftLinear laws v' _ _ x),
      Matrix.mul_assoc, key, Matrix.mul_zero]
  · -- a letter of the second output word: the second map kills the selection
    have key := RT.tensorConjAt_sel laws (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
      (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
      (RT.mulHom_mul (RT.slotAction_mul_eq laws _) (hA.mul_hom _))
      (ψ := RT.adj (A (nodeTwist T.σ u' v' ρ)) * RT.slotAction (Expr.top g ℓ.2.2)⁻¹) hψ₁ hψ₂ hrel
      (Ts := T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p)
      (Ths := T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
        (RT.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p))
      (Tq := 1) (St := T.selAtL laws u' (leftLift T.σ u' ρ) p')
      (Sq := 1 - T.selAtL laws v' (leftLift T.σ v' ρ) (fun k => r (k + v.length)))
      (T.selAtL_rightLin laws u _ p) (T.selAtL_rightLin laws u _ _) hconj
      (T.unitL_rightLin (laws := laws) (mat := mat) (readers := R₀.readerCount) (hreaders := hreaders) hA
        (leftLift T.σ v' ρ) f ℓ.2.1)
      (T.unitL_twistedBy (laws := laws) (mat := mat) (readers := R₀.readerCount) (hreaders := hreaders) hA ρ g ℓ.2.2)
      (fun x => by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, T.selAtL_leftLinear laws v' _ _ x])
      (by rw [Matrix.one_mul])
      (by rw [Matrix.sub_mul, Matrix.one_mul]; erw [hz₂]; rw [sub_zero])
    rw [firstOn_one', Matrix.one_mul, passOn_sub', passOn_one, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at key
    rw [Matrix.mul_assoc, key, Matrix.mul_zero]

end Tensor


section Main

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

theorem selAtL_congr_lt (T : LiftedLetters RT R₀.letters H) (laws : RT.Laws) (u : List (Fin R₀.letters)) (l : H)
    {p q : ℕ → ℕ} (h : ∀ k < u.length, p k = q k) : T.selAtL laws u l p = T.selAtL laws u l q := by
  unfold LiftedLetters.selAtL
  rw [selAt_eq_of_agree laws (T.word u l) (fun k hk => h k (by rwa [T.length_word] at hk))]

/-- **A leaf vanishes on an input that its labels do not read**: a reader or a
reader layer at a position other than its label, a read cup or read cap off the diagonal of its turn slots, a table
where its clause fails. -/
theorem leaf_unitL_sel_eq_zero
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (htabV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
      T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0) :
    ∀ (c : CExpr R₀.signature), (∀ f g, c ≠ .comp f g) → (∀ f g, c ≠ .tensor f g) →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y t : List (Fin d)),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hr E.2.2 ℓ ps y → Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t →
        ∀ su : TSel R₀.readerCount, su.letters = E.1 →
        ¬ T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t su →
        T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) su.pos = 0
  | .comp f g, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl (h f g)
  | .tensor f g, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl (h f g)
  | .occ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn => absurd trivial hn
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn => absurd trivial hn
  | .table l s t', _, _, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, su, hsu, hn => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE'
      obtain ⟨e, he, rfl, rfl⟩ := hE'
      simp only [wordCoords, turnCoords, he] at hw
      exact htabV l s t' hE ρ ℓ t su hc hw hsu hn
  | .read a, _, _, E, ps, hE, ρ, ℓ, y, t, hc, hy, _, su, _, hn => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      unfold Agrees at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rcases hrest
      rename_i t0
      simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      have htv : t0.val = (ℓ.2 : ℕ) := by rw [← hp]; rfl
      simp only [StrandCompatibleCL, List.head?_cons] at hn
      change T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.read a) ℓ * _ = 0
      rw [T.unitL_read hA ρ a ℓ hc]
      exact T.liftedReader_mul_selAtL hreaders laws _ a ℓ.2 _ (by rw [← htv]; exact hn)
  | .select ls, _, _, E, ps, hE, ρ, ℓ, y, t, hc, hy, _, su, _, hn => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      simp only [StrandCompatibleCL, readsSel_of_agrees code hr ls ℓ y hy] at hn
      exact T.unitL_readsOn_selAtL_eq_zero hA hT hR hact1 ls ρ ℓ su.pos hc fun h => hn fun k hk => (h k hk).symm
  | .cup q, _, _, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, su, hsu, hn => by
      simp only [CExpr.expandVars, hcupX, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have r := readsSel_of_agrees code hr _ ℓ.2.2 _ (agrees_readCupG code hr _ ℓ _ hw)
      simp only [StrandCompatibleCL, r] at hn
      have hsu' : su = [] := List.map_eq_nil_iff.mp hsu
      subst hsu'
      have hlen : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length =
          (portWordAt ws q).length + (portWordAt ws q).length := by
        simp [SymPlGH.Record.Direct.length_dualWord]
      have hD : ¬ TurnDiag (portWordAt ws q).length (slotPos t) := fun hD =>
        hn (turnDiag_congr (fun k hk => (pos_of_readsSel _ t _ r k (by rw [hlen]; exact hk)).symm) hD)
      have hw' : Agrees code hr (readCup X.letterOf letterCup (portWordAt ws q)) ℓ
          (readSlots (readCup X.letterOf letterCup (portWordAt ws q))) t := by
        rw [hcupT]
        exact hw
      rw [I.cupVanish (portWordAt ws q) ρ ℓ t hc hw' hD, Matrix.zero_mul]
  | .cap q, _, _, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, su, hsu, hn => by
      by_cases hrw : railWord rail (portWordAt ws q) = true
      · have h0 : turnCoords X letterCup ws (.cap q) = [] := by
          rw [turnCoords_cap_of (letterCup := letterCup) (hcapX _),
            SymPlGH.Record.Direct.wordCapAt_of_railWord hrw, readSlots_wordCap_of hcapS]
        exact absurd (by simp [StrandCompatibleCL, h0]) hn
      have hcap := cap_eq_readCap_of hcapX (by simpa using hrw)
      simp only [CExpr.expandVars, hcap, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have hq : wordCoords ws X (turnCoords X letterCup ws) (.cap q) =
          (readsSlots ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)).map (· + 1) := by
        show turnCoords X letterCup ws (.cap q) = _
        rw [turnCoords_cap_of (letterCup := letterCup) hcap, readSlots_readCap_of hcapS]
      rw [hq] at hw
      have r := readsSel_of_agrees code hr _ ℓ.2.1 _ (agrees_readCapG code hr _ ℓ _ hw)
      simp only [StrandCompatibleCL, r] at hn
      split_ifs at hn
      · exact absurd trivial hn
      have hlen : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length =
          (portWordAt ws q).length + (portWordAt ws q).length := by
        simp [SymPlGH.Record.Direct.length_dualWord]
      by_cases hA' : RecordDatum.Agree ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
          su.pos (readsTSel _ ℓ.2.1).pos
      · have hD : ¬ TurnDiag (portWordAt ws q).length (slotPos t) := fun hD =>
          hn ⟨hA', turnDiag_congr (fun k hk => (pos_of_readsSel _ t _ r k (by rw [hlen]; exact hk)).symm) hD⟩
        have hw' : Agrees code hr (readCap X.letterOf letterCap (portWordAt ws q)) ℓ
            (readSlots (readCap X.letterOf letterCap (portWordAt ws q))) t := by
          rw [readSlots_readCap_of hcapS]
          exact hw
        rw [I.capVanish (portWordAt ws q) (by simpa using hrw) ρ ℓ t hc hw' hD, Matrix.zero_mul]
      · change T.unitL laws mat A R₀.readerCount hreaders ρ
          (Expr.comp (readsOn (S := R₀.signature) _) (wordCap X.letterOf letterCap (portWordAt ws q))) ℓ * _ = 0
        rw [T.unitL_comp hA ρ _ _ ℓ hc, Matrix.mul_assoc,
          T.unitL_readsOn_selAtL_eq_zero hA hT hR hact1 _ ρ ℓ.2.1 su.pos hc.1 fun h => hA' fun k hk => (h k hk).symm,
          Matrix.mul_zero]

/-- **A leaf other than an occurrence vanishes off its carried output**: a
reader layer outputs the positions it reads, a word node keeps the selected parts off the summed letters. -/
theorem leaf_selAtL_unitL_eq_zero
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (c : CExpr R₀.signature) (hc1 : ∀ f g, c ≠ .comp f g) (hc2 : ∀ f g, c ≠ .tensor f g) (hocc : isOccC c = false)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y t : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ)
    (hy : Agrees code hr E.2.2 ℓ ps y) (hw : Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t)
    (su sv : TSel R₀.readerCount) (hsu : su.letters = E.1)
    (hn : ¬ AgreeS sm (outLettersC X ws c) sv.pos
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t su).pos) :
    T.selAtL laws E.2.1 (leftLift T.σ E.2.1 ρ) sv.pos *
      (T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) su.pos) = 0 := by
  have hk : T.KeepsSelSL laws sm hreaders couponOutL mat A act E.2.2 := by
    cases c with
    | comp f g => exact absurd rfl (hc1 f g)
    | tensor f g => exact absurd rfl (hc2 f g)
    | occ k => exact absurd hocc (by simp [isOccC])
    | read a =>
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact T.keepsSelSL_of_keepsSelL (keepsSelL_of_isReads I.couponLetters hA hT hR _ trivial)
    | select ls =>
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact T.keepsSelSL_of_keepsSelL (keepsSelL_of_isReads I.couponLetters hA hT hR _ (isReads_readsOn ls))
    | table l s t' => exact I.wordKeeps (.table l s t') trivial hE
    | identity q => exact I.wordKeeps (.identity q) trivial hE
    | cup q => exact I.wordKeeps (.cup q) trivial hE
    | cap q => exact I.wordKeeps (.cap q) trivial hE
  have hfl := flowCL_spec I.couponLetters I.top I.tableFlow hcupX hinP houtP c hE ρ ℓ y t hc hy hw su hsu
  have hv := outLettersC_spec X ws c hE
  refine hk ρ ℓ su hsu hc sv.pos fun hag => hn ?_
  rw [hfl, ← hv]
  exact hag.symm

/-- A leaf block vanishes when its positions are no witness. -/
theorem leaf_block_eq_zero
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htabV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
      T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0)
    (c : CExpr R₀.signature) (hc1 : ∀ f g, c ≠ .comp f g) (hc2 : ∀ f g, c ≠ .tensor f g)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y t : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ)
    (hy : Agrees code hr E.2.2 ℓ ps y) (hw : Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t)
    (su sv : TSel R₀.readerCount) (hsu : su.letters = E.1)
    (hn : ¬ (T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t su ∧
      (isOccC c = false → AgreeS sm (outLettersC X ws c) sv.pos
        (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t su).pos))) :
    T.selAtL laws E.2.1 (leftLift T.σ E.2.1 ρ) sv.pos *
      (T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) su.pos) = 0 := by
  by_cases hcomp : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t su
  · by_cases ho : isOccC c = false
    · exact leaf_selAtL_unitL_eq_zero I hA hT hR hcupX hinP houtP c hc1 hc2 ho hE ρ ℓ y t hc hy hw su sv hsu
        (fun hag => hn ⟨hcomp, fun _ => hag⟩)
    · exact absurd ⟨hcomp, fun h => absurd h ho⟩ hn
  · rw [leaf_unitL_sel_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS htabV c hc1 hc2 hE ρ ℓ y t hc hy hw su hsu
      hcomp, Matrix.mul_zero]

/-- **Every block of an expression off its witnessed positions vanishes**: a block of the value at the unit between selections of the input and the
output positions is zero unless the positions are a witness (`PosWit`). -/
theorem selAtL_unitL_eq_zero_of_not_posWit
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htabV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
      T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0) :
    ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y t : List (Fin d)),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hr E.2.2 ℓ ps y → Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t →
        ∀ su sv : TSel R₀.readerCount, su.letters = E.1 → sv.letters = E.2.1 →
        ¬ PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t su sv →
        T.selAtL laws E.2.1 (leftLift T.σ E.2.1 ρ) sv.pos *
          (T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) su.pos) = 0
  | .occ k, _, _, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, _, hn =>
      leaf_block_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV (.occ k) (by simp) (by simp) hE ρ ℓ
        y t hc hy hw su sv hsu hn
  | .read a, _, _, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, _, hn =>
      leaf_block_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV (.read a) (by simp) (by simp) hE ρ ℓ
        y t hc hy hw su sv hsu hn
  | .select ls, _, _, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, _, hn =>
      leaf_block_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV (.select ls) (by simp) (by simp) hE
        ρ ℓ y t hc hy hw su sv hsu hn
  | .identity q, _, _, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, _, hn =>
      leaf_block_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV (.identity q) (by simp) (by simp) hE
        ρ ℓ y t hc hy hw su sv hsu hn
  | .cup q, _, _, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, _, hn =>
      leaf_block_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV (.cup q) (by simp) (by simp) hE ρ ℓ
        y t hc hy hw su sv hsu hn
  | .cap q, _, _, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, _, hn =>
      leaf_block_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV (.cap q) (by simp) (by simp) hE ρ ℓ
        y t hc hy hw su sv hsu hn
  | .table l s t', _, _, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, _, hn =>
      leaf_block_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV (.table l s t') (by simp) (by simp)
        hE ρ ℓ y t hc hy hw su sv hsu hn
  | .comp f g, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, hsv, hn => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        have hcs : castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs] at hE
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hvo : v = outLettersC X ws f := outLettersC_spec X ws f hf
        change T.selAtL laws w (leftLift T.σ w ρ) sv.pos *
          (T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.comp e e') ℓ * _) = 0
        rw [T.unitL_comp hA ρ _ _ ℓ hc, Matrix.mul_assoc, sum_selAtL_mul (T := T) laws v (leftLift T.σ v ρ)
          (T.unitL laws mat A R₀.readerCount hreaders ρ e ℓ.2.1 * T.selAtL laws u (leftLift T.σ u ρ) su.pos),
          Matrix.mul_sum, Matrix.mul_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hμ := T.letters_choiceSel hreaders v (leftLift T.σ v ρ) c
        have hpos := T.pos_choiceSel hreaders v (leftLift T.σ v ρ) c
        have key : ¬ PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ f
            (y.take pf.length) (t.take (nTurns X ws letterCup f)) su (T.choiceSel hreaders v (leftLift T.σ v ρ) c) ∨
            ¬ PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ g
            (y.drop pf.length) (t.drop (nTurns X ws letterCup f)) (T.choiceSel hreaders v (leftLift T.σ v ρ) c) sv := by
          by_contra hh
          rw [not_or, not_not, not_not] at hh
          refine hn ⟨T.choiceSel hreaders v (leftLift T.σ v ρ) c, hμ.trans hvo, ?_, ?_⟩
          · rw [nf]; exact hh.1
          · rw [nf]; exact hh.2
        rcases key with h1 | h2
        · have z := selAtL_unitL_eq_zero_of_not_posWit I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV f hf
            ρ ℓ.2.1 _ _ hc.1 hyf hwf su _ hsu hμ h1
          rw [hpos] at z
          rw [z, Matrix.mul_zero, Matrix.mul_zero]
        · have z := selAtL_unitL_eq_zero_of_not_posWit I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV g hg
            ρ ℓ.2.2 _ _ hc.2.1 hyg hwg _ sv hμ hsv h2
          rw [hpos] at z
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (T.selAtL laws v _ c.pos), z,
            Matrix.zero_mul]
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, su, sv, hsu, hsv, hn => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
        have hvo : (outLettersC X ws f).length = v.length := by rw [← outLettersC_spec X ws f hf]
        have htopg : topCL code act inProgram outP g (y.drop (nVars f)) ρ = Expr.top e' ℓ.2.2 := by
          rw [nf]; exact I.top g hg ρ ℓ.2.2 _ hc.2.1 hyg
        simp only [PosWit] at hn
        rw [htopg, hlen, hvo, houtP g hg, hinP f hf, permLift_wordPerm, permLift_wordPerm, nf] at hn
        have e₀ : TSel.letters (su.take u.length) = u := by rw [TSel.letters_take, hsu, List.take_left' rfl]
        have e₂ : TSel.letters (su.drop u.length) = u' := by rw [TSel.letters_drop, hsu, List.drop_left' rfl]
        have f₀ : TSel.letters (sv.take v.length) = v := by rw [TSel.letters_take, hsv, List.take_left' rfl]
        have f₂ : TSel.letters (sv.drop v.length) = v' := by rw [TSel.letters_drop, hsv, List.drop_left' rfl]
        have hm₁ : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (su.take u.length)) = u := by
          rw [T.letters_moveSel, e₀]
        have hpm : (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
            (su.take u.length)).pos = RT.movePos (Expr.top e' ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ)))
              (TSel.pos (su.take u.length)) :=
          T.pos_moveSel R₀.readerCount hreaders _ _ _ e₀
        have hsp : su.pos = RT.appendPos (T.word u (leftLift T.σ (u ++ u') ρ)) (TSel.pos (su.take u.length))
            (TSel.pos (su.drop u.length)) :=
          TSel.pos_split su hsu _ (T.length_word u _)
        have hdrop : (fun k => sv.pos (k + v.length)) = TSel.pos (sv.drop v.length) := by
          funext k
          simp only [TSel.pos, List.getElem?_drop, Nat.add_comm v.length k]
        change T.selAtL laws (v ++ v') (leftLift T.σ (v ++ v') ρ) sv.pos *
          (T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.tensor e e') ℓ *
            T.selAtL laws (u ++ u') (leftLift T.σ (u ++ u') ρ) su.pos) = 0
        rw [hsp]
        refine selAtL_unitL_tensor_eq_zero T hA hT hR ρ e e' ℓ hc _ _ sv.pos ?_
        by_cases hWf : PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
            (leftLift T.σ v' ρ) f (y.take pf.length) (t.take (nTurns X ws letterCup f))
            (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
              (su.take u.length)) (sv.take v.length)
        · right
          have z := selAtL_unitL_eq_zero_of_not_posWit I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV g hg
            ρ ℓ.2.2 _ _ hc.2.1 hyg hwg _ _ e₂ f₂ fun hB => hn ⟨hWf, hB⟩
          rw [hdrop]
          exact z
        · left
          have z := selAtL_unitL_eq_zero_of_not_posWit I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV f hf
            (leftLift T.σ v' ρ) ℓ.2.1 _ _ hc.1 hyf hwf _ _ hm₁ f₀ hWf
          rw [hpm] at z
          rw [selAtL_congr_lt T laws v _ (q := TSel.pos (sv.take v.length)) (fun k hk => by simp [TSel.pos, List.getElem?_take_of_lt hk])]
          exact z
      · exact absurd hE (by simp)

/-- **A labelling consistent at a lift with a nonzero lifted record witnesses positions** (Section 14.10, Lemma 14.46): the lifted term of the closed expansion is the
left extension of its value at the unit, which vanishes off the witnessed positions. -/
theorem posWit_of_liftRecord
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htabV : ∀ (l : ℕ) (s t : ℕ × Bool) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws (.table l s t) = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2)
      (τ : List (Fin d)) (tu : TSel R₀.readerCount),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
      Agrees code hr E.2.2 ℓ (readSlots E.2.2) τ → tu.letters = E.1 → ¬ tabC l s t ρ τ tu →
      T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) tu.pos = 0)
    {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ρ : H)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (y t : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ)
    (hy : Agrees code hr e ℓ ps y) (hw : Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t)
    (hne : Expr.readRoot RT.comul RT.root RT.reading
      (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
        (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) ≠ 0) :
    PosWit T sm hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] [] := by
  by_contra hn
  have z := selAtL_unitL_eq_zero_of_not_posWit I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP htabV c h ρ ℓ y t
    hc hy hw [] [] rfl rfl hn
  simp only [T.selAtL_nil, Matrix.one_mul, Matrix.mul_one] at z
  apply hne
  rw [T.liftTerm_eq_leftExtend R₀.readerCount hreaders ρ e ℓ, z, RT.leftExtend_zero laws, map_zero]

end Main

end SymPlGH.Paper.Section14Record
