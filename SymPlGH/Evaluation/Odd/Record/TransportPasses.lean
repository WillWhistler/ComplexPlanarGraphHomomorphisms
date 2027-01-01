module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCornerMate
public import SymPlGH.Evaluation.Odd.Record.RecordFamily

/-!
# A support transported through the pieces passes the ranges of their letter algebras

Lemma 15.17 (minimal available projections `h ≤ p`, `k ≤ q` correspond bijectively by
`h Y = Y k`; the letter algebra `H_Y` of a selected piece and, for a word, the projections letter by letter;
the mate of a reader on the dual pair, obtained by bending through the cup of
the pair).

Let `e` be a central element whose left cut of the reader `Θ` of a piece is the right cut by a central `k`:
`e Θ = Θ k` (`h Y = Y k`). Then:

* the mate transports back: `k Θ^∨ = Θ^∨ e` (`mateLetter_transport`), from the two identities of the mate with the
  cuts, `(Θ k)^∨ = k Θ^∨` (`mateLetter_rcut`) and `(e Θ)^∨ = Θ^∨ e` (`mateLetter_ocut`): the cup and the cap are
  balanced (`rcut_eq_ocut_of_state`, `rcut_eq_ocut_of_nil`), and right cuts pass maps on their left
  (`ocomp_rcut`);
* so `e` passes the letter algebra of the piece: `e Q = Q e` for `Q = Θ ⊗ Θ^∨` (`pieceCorner_ocut_eq_rcut`), and
  for any bimodule map composed on the left of `Q` (`ocomp_pieceCorner_ocut_eq_rcut`);
* for a word, letter by letter (`projWord_ocut_eq_rcut`);
* and the equality of the two cuts on a bimodule map `Q` is the passing of `e` on its range
  (`passesOn_of_ocut_eq_rcut`), so `e` passes the ranges of the letter algebras of all words
  (`passesOn_projWord_of_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### Cuts across transports of the words -/

/-- The cut respects heterogeneous equality along equalities of words. -/
theorem heq_ocut_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (h : HEq f f') (z : R.Reg → L.K) : HEq (ocut R z f) (ocut R z f') := by
  subst hu; subst hv; cases eq_of_heq h; rfl

/-- The right cut respects heterogeneous equality along equalities of words. -/
theorem heq_rcut_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (h : HEq f f') (k : R.Reg → L.K) : HEq (rcut laws k f) (rcut laws k f') := by
  subst hu; subst hv; cases eq_of_heq h; rfl

/-- The right cut commutes with transport. -/
theorem rcut_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (k : R.Reg → L.K)
    (f : R.OMap u v) : rcut laws k (ocast R hu hv f) = ocast R hu hv (rcut laws k f) := by
  subst hu; subst hv; rfl

/-- The right cut of a bimodule map is a bimodule map. -/
theorem obimod_rcut {u v : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k) {f : R.OMap u v}
    (hf : R.OBimod laws f) : R.OBimod laws (rcut laws k f) :=
  obimod_ocast _ _ (obimod_otensor hf (obimod_ocut hk (obimod_oid laws [])))

/-! ### Right cuts and balanced maps -/

/-- **A right cut passes a map on its left**: `g (f k) = (g f) k`. -/
theorem ocomp_rcut {u v w : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k) (g : R.OMap v w)
    (f : R.OMap u v) (hg : R.LeftLinear g) (hf : R.OBimod laws f) :
    ocomp laws g (rcut laws k f) = rcut laws k (ocomp laws g f) := by
  have hc : R.OBimod laws (ocut R k (oid laws [])) := obimod_ocut hk (obimod_oid laws [])
  have e1 : otensor laws (ocomp laws g f) (ocut R k (oid laws [])) =
      ocomp laws (otensor laws g (oid laws [])) (otensor laws f (ocut R k (oid laws []))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hf (obimod_oid laws []), ocomp_oid_left laws _ hc.1]
  apply eq_of_heq
  unfold rcut
  rw [e1, otensor_oid_nil laws g hg]
  exact (heq_ocomp (List.append_nil u).symm (List.append_nil v).symm (List.append_nil w).symm
    (heq_ocast _ _ _).symm (heq_ocast _ _ _)).trans (heq_ocast _ _ _).symm

/-- **A bimodule state is balanced**: its right cut by a central element is its left cut. -/
theorem rcut_eq_ocut_of_state {w : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k)
    {x : R.OMap [] w} (hx : R.OBimod laws x) : rcut laws k x = ocut R k x := by
  have hc : R.OBimod laws (ocut R k (oid laws [])) := obimod_ocut hk (obimod_oid laws [])
  have e1 : otensor laws x (ocut R k (oid laws [])) =
      ocomp laws (otensor laws x (oid laws [])) (otensor laws (oid laws []) (ocut R k (oid laws []))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) (obimod_oid laws []), ocomp_oid_right,
      ocomp_oid_left laws _ hc.1]
  have e2 : ocomp laws x (ocut R k (oid laws [])) = ocut R k x := by
    rw [ocomp_ocut_right laws hk x (oid laws []) hx.1 hx.2.1, ocomp_oid_right]
  apply eq_of_heq
  unfold rcut
  rw [e1, oid_nil_otensor laws _ hc.1, otensor_oid_nil laws x hx.1]
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp (by simp) (by simp) (List.append_nil w) (heq_ocast _ _ _) HEq.rfl).trans ?_
  exact heq_of_eq e2

/-- **A bimodule map onto the empty word is balanced**: its right cut by a central element is its left cut. -/
theorem rcut_eq_ocut_of_nil {u : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k)
    {f : R.OMap u []} (hf : R.OBimod laws f) : rcut laws k f = ocut R k f := by
  have hc : R.OBimod laws (ocut R k (oid laws [])) := obimod_ocut hk (obimod_oid laws [])
  have e1 : otensor laws f (ocut R k (oid laws [])) =
      ocomp laws (otensor laws (oid laws []) (ocut R k (oid laws []))) (otensor laws f (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hf hc, ocomp_oid_left laws _ hf.1, ocomp_oid_right]
  have e2 : ocomp laws (ocut R k (oid laws [])) f = ocut R k f := by
    rw [← ocut_ocomp, ocomp_oid_left laws _ hf.1]
  apply eq_of_heq
  unfold rcut
  rw [e1, oid_nil_otensor laws _ hc.1, otensor_oid_nil laws f hf.1]
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp (List.append_nil u) (by simp) (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
  exact heq_of_eq e2

/-! ### The mate and the cuts -/

/-- **The mate of a left cut is the right cut of the mate**: `(e Θ)^∨ = Θ^∨ e`. -/
theorem mateLetter_ocut {b : Fin R.letters} {Θ : R.OMap [b] [b]} {e : R.Reg → L.K} (he : R.IsCentral e)
    (hΘ : R.OBimod laws Θ) : mateLetter laws b (ocut R e Θ) = rcut laws e (mateLetter laws b Θ) := by
  have hΘe : R.OBimod laws (ocut R e Θ) := obimod_ocut he hΘ
  have hcap : R.OBimod laws (otensor laws (ocap laws b) (oid laws [R.dual b])) :=
    obimod_otensor (obimod_ocap laws b) (obimod_oid laws _)
  have hbend : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have h1b : R.OBimod laws (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ)) :=
    obimod_otensor (obimod_oid laws _) hbend
  have eb : letterBend laws b (ocut R e Θ) = rcut laws e (letterBend laws b Θ) := by
    rw [rcut_eq_ocut_of_state he hbend]
    show ocomp laws (otensor laws (ocut R e Θ) (oid laws [R.dual b])) (ocup laws b) =
      ocut R e (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b))
    rw [otensor_ocut_left laws he, ocut_ocomp]
  apply eq_of_heq
  refine (heq_mateLetter_bent hΘe).trans ?_
  refine HEq.trans ?_ (heq_rcut_of_heq (by simp) (by simp) (heq_mateLetter_bent hΘ).symm e)
  rw [eb, otensor_rcut_right, ocomp_rcut he _ _ hcap.1 h1b]

/-- **The mate of a right cut is the left cut of the mate**: `(Θ k)^∨ = k Θ^∨`. -/
theorem mateLetter_rcut {b : Fin R.letters} {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hΘ : R.OBimod laws Θ) : mateLetter laws b (rcut laws k Θ) = ocut R k (mateLetter laws b Θ) := by
  have hc : R.OBimod laws (ocut R k (oid laws [R.dual b])) := obimod_ocut hk (obimod_oid laws _)
  have hck : R.OBimod laws (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b]))) :=
    obimod_otensor (obimod_oid laws _) hc
  have hcap : R.OBimod laws (otensor laws (ocap laws b) (oid laws [R.dual b])) :=
    obimod_otensor (obimod_ocap laws b) (obimod_oid laws _)
  have hbend : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have hr : R.OBimod laws (rcut laws k (oid laws [R.dual b, b])) := obimod_rcut hk (obimod_oid laws _)
  -- the bend of the cut map: the cut moves to the dual letter
  have eb : letterBend laws b (rcut laws k Θ) =
      ocomp laws (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b]))) (letterBend laws b Θ) := by
    show ocomp laws (otensor laws (rcut laws k Θ) (oid laws [R.dual b])) (ocup laws b) =
      ocomp laws (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b])))
        (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b))
    rw [otensor_rcut_left laws hk _ _ (leftLinear_oid laws _), ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ hΘ hc, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right]
  -- the cut between the dual letter and the letter is absorbed by the cap on its left
  have ecap : ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b]))
      (otensor laws (oid laws [R.dual b]) (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b]))) :
        R.OMap ([R.dual b] ++ ([b] ++ [R.dual b])) ([R.dual b] ++ ([b] ++ [R.dual b]))) =
      ocut R k (otensor laws (ocap laws b) (oid laws [R.dual b])) := by
    have e1 : HEq (otensor laws (oid laws [R.dual b]) (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b]))))
        (otensor laws (rcut laws k (oid laws [R.dual b, b])) (oid laws [R.dual b])) := by
      rw [otensor_rcut_left laws hk _ _ (leftLinear_oid laws _)]
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws [R.dual b] [b])) HEq.rfl
    have e2 : ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b]))
        (otensor laws (rcut laws k (oid laws [R.dual b, b])) (oid laws [R.dual b])) =
        ocut R k (otensor laws (ocap laws b) (oid laws [R.dual b])) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hr (obimod_oid laws _), ocomp_oid_right,
        ocomp_rcut hk _ _ (obimod_ocap laws b).1 (obimod_oid laws _), ocomp_oid_right,
        rcut_eq_ocut_of_nil hk (obimod_ocap laws b), otensor_ocut_left laws hk]
    apply eq_of_heq
    exact (heq_ocomp (by simp) (by simp) rfl HEq.rfl e1).trans (heq_of_eq e2)
  have e3 := (oid_otensor_ocomp (otensor laws (oid laws [b]) (ocut R k (oid laws [R.dual b])))
    (letterBend laws b Θ) hck [R.dual b])
  apply eq_of_heq
  refine (heq_mateLetter_bent (obimod_rcut hk hΘ)).trans ?_
  refine HEq.trans ?_ (heq_ocut_of_heq (by simp) (by simp) (heq_mateLetter_bent hΘ).symm k)
  have key : ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b]))
      (otensor laws (oid laws [R.dual b]) (letterBend laws b (rcut laws k Θ)) :
        R.OMap ([R.dual b] ++ []) ([R.dual b] ++ [b, R.dual b])) =
      ocut R k (ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b]))
        (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ) :
          R.OMap ([R.dual b] ++ []) ([R.dual b] ++ [b, R.dual b]))) := by
    rw [eb, e3]
    exact (ocomp_assoc laws _ _ _).trans ((congrArg (fun t => ocomp laws t
      (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ))) ecap).trans
      (ocut_ocomp (laws := laws) k _ _).symm)
  exact heq_of_eq key

/-- **The mate transports back** (Lemma 15.17, the construction on the dual): if `e Θ = Θ k`, then
`k Θ^∨ = Θ^∨ e`. -/
theorem mateLetter_transport {b : Fin R.letters} {Θ : R.OMap [b] [b]} {e k : R.Reg → L.K} (he : R.IsCentral e)
    (hk : R.IsCentral k) (hΘ : R.OBimod laws Θ) (h : ocut R e Θ = rcut laws k Θ) :
    ocut R k (mateLetter laws b Θ) = rcut laws e (mateLetter laws b Θ) := by
  rw [← mateLetter_rcut hk hΘ, ← h, mateLetter_ocut he hΘ]

/-! ### Passing the letter algebras -/

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **A support transported through a piece passes its letter algebra** (Lemma 15.17): if `e Θ_a = Θ_a k`, then
`e Q_a = Q_a e` for `Q_a = Θ_a ⊗ Θ_a^∨`. -/
theorem pieceCorner_ocut_eq_rcut (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a)) {e k : R.Reg → L.K}
    (he : R.IsCentral e) (hk : R.IsCentral k) (a : Fin p) (h : ocut R e (rd a) = rcut laws k (rd a)) :
    ocut R e (pieceCorner laws rd a) = rcut laws e (pieceCorner laws rd a) := by
  rw [pieceCorner_eq_otensor_mate snake hrb a, ← otensor_ocut_left laws he, h,
    otensor_rcut_left laws hk _ _ (leftLinear_mateLetter laws _ _), mateLetter_transport he hk (hrb a) h,
    otensor_rcut_right]

/-- **The same for a bimodule map composed on the left of the corner** (the letter algebra of Lemma 15.17 as the
range of a projection `P_a Q_a`). -/
theorem ocomp_pieceCorner_ocut_eq_rcut (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a)) {e k : R.Reg → L.K}
    (he : R.IsCentral e) (hk : R.IsCentral k) (a : Fin p) (h : ocut R e (rd a) = rcut laws k (rd a))
    {P : R.OMap [base a, R.dual (base a)] [base a, R.dual (base a)]} (hP : R.OBimod laws P) :
    ocut R e (ocomp laws P (pieceCorner laws rd a)) = rcut laws e (ocomp laws P (pieceCorner laws rd a)) := by
  rw [← ocomp_ocut_right laws he P _ hP.1 hP.2.1, pieceCorner_ocut_eq_rcut snake hrb he hk a h,
    ocomp_rcut he P _ hP.1 (pieceCorner_bimod hrb a)]

/-- **A central element passing the letter algebras passes those of every word**, letter by letter. -/
theorem projWord_ocut_eq_rcut {e : R.Reg → L.K} (he : R.IsCentral e) (Q : R.LetterProjections base)
    (hQb : ∀ a, R.OBimod laws (Q a)) (hQ : ∀ a, ocut R e (Q a) = rcut laws e (Q a)) :
    ∀ U : List (Fin p), ocut R e (projWord laws Q U) = rcut laws e (projWord laws Q U)
  | [] => (rcut_oid_nil he).symm
  | a :: U => by
    show ocut R e (ocast R _ _ (otensor laws (Q a) (projWord laws Q U))) =
      rcut laws e (ocast R _ _ (otensor laws (Q a) (projWord laws Q U)))
    rw [ocut_ocast, rcut_ocast, ← otensor_ocut_left laws he, hQ a,
      otensor_rcut_left laws he _ _ (leftLinear_projWord laws Q hQb U), projWord_ocut_eq_rcut he Q hQb hQ U,
      otensor_rcut_right]

/-! ### From the two cuts to the passing on the range -/

/-- **The equality of the left and the right cut on a bimodule map is the passing of the cut on its range**
(Lemma 15.17): `z Q = Q z` gives `(L_z ⊗ 1) Q c⁻¹ = Q c⁻¹ (1 ⊗ L_z)`. -/
theorem passesOn_of_ocut_eq_rcut {w : List (Fin R.letters)} {z : R.Reg → L.K}
    {Q : R.OMap w w} (hQ : R.OBimod laws Q) (h : ocut R z Q = rcut laws z Q) :
    PassesOn (R.leftMul z) (wordPassage (R.refPassage laws) w) (atUnit (R.regAlgebra laws) Q) := by
  -- the two cuts as tensor products with the empty word
  have h1 : otensor laws Q (ocut R z (oid laws [])) = ocut R z (otensor laws Q (oid laws [])) := by
    apply eq_of_heq
    unfold rcut at h
    rw [otensor_oid_nil laws Q hQ.1, ocut_ocast]
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    rw [h]
    exact (heq_ocast _ _ _).symm
  -- read at the unit
  have hat : ∀ {u' v' : List (Fin R.letters)} (g : R.OMap u' v'),
      atUnit (R.regAlgebra laws) (otensor laws Q g) =
        (tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) Q g).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w v'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w u')) := by
    intro u' v' g
    rw [otensor, tensorNode, R.leftExtend_submatrix laws, atUnit_leftExtend]
  have hos : onSecond (WordIdx R.letterDim w)
      (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) = 1 := by
    ext ⟨y, q⟩ ⟨y', q'⟩
    simp only [onSecond, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hy : y = y' <;> by_cases hq : q = q' <;> simp [hy, hq]
  have hcz : atUnit (R.regAlgebra laws) (ocut R z (oid laws [])) =
      R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K) := by
    rw [atUnit_ocut, oid_eq_leftExtend, atUnit_leftExtend, Matrix.mul_one]
  have h2 := congrArg (atUnit (R.regAlgebra laws)) h1
  rw [hat, atUnit_ocut, hat, ← kron_one_mul_submatrix] at h2
  have h3 : tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) Q (ocut R z (oid laws [])) =
      (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w × WordIdx R.letterDim [])
        (WordIdx R.letterDim w × WordIdx R.letterDim []) L.K)) *
        tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) Q (oid laws []) := by
    ext p q
    have := congrFun (congrFun h2 ((Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w [])).symm p))
      ((Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w [])).symm q)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    exact this
  rw [tensorConj_eq, tensorConj_eq, hcz, onSecond_kron_eq_kronFirst, onFirst_mul_kronFirst, oid_eq_leftExtend,
    atUnit_leftExtend, hos, Matrix.mul_one, ← Matrix.mul_assoc, ← onFirst_leftMul] at h3
  have h4 := congrArg (· * passFirstInv (wordPassage (R.refPassage laws) w) (WordIdx R.letterDim [])) h3
  simp only [Matrix.mul_assoc, passFirst_mul_inv, Matrix.mul_one] at h4
  unfold PassesOn
  ext ⟨i, v⟩ ⟨y, j⟩
  have := congrFun (congrFun h4 (i, (v, ()))) (y, (j, ()))
  simp only [onFirst, Matrix.of_apply, eq_self, ite_true, mul_one] at this
  rw [Matrix.mul_assoc]
  exact this.symm

/-- **A support transported through every piece passes the ranges of the letter algebras of all words**
(Lemma 15.17): if `e Θ_a = Θ_a k_a` for every piece, `e` passes the range of `⊗_a P_a Q_a` for bimodule maps `P_a`. -/
theorem passesOn_projWord_of_transport (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a))
    (P : R.LetterProjections base) (hPb : ∀ a, R.OBimod laws (P a)) {e : R.Reg → L.K} (he : R.IsCentral e)
    (k : Fin p → R.Reg → L.K) (hk : ∀ a, R.IsCentral (k a)) (h : ∀ a, ocut R e (rd a) = rcut laws (k a) (rd a))
    (U : List (Fin p)) :
    PassesOn (R.leftMul e) (wordPassage (R.refPassage laws) (R.jflat base U))
      (atUnit (R.regAlgebra laws) (projWord laws (fun a => ocomp laws (P a) (pieceCorner laws rd a)) U)) :=
  passesOn_of_ocut_eq_rcut
    (obimod_projWord laws _ (fun a => obimod_ocomp (hPb a) (pieceCorner_bimod hrb a)) U)
    (projWord_ocut_eq_rcut he _ (fun a => obimod_ocomp (hPb a) (pieceCorner_bimod hrb a))
      (fun a => ocomp_pieceCorner_ocut_eq_rcut snake hrb he (hk a) a (h a) (hPb a)) U)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
