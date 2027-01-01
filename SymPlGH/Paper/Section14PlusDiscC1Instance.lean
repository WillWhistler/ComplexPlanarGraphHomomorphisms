module

public import SymPlGH.Paper.Section14PlusDiscC1Hyps

/-!
# The pieces of a key of Rule 1 from its facts at the tuples (Lemma 14.50, in the proof of Lemma 14.36)

The stations and the station rows of the discs of an arrangement of a code as lists (`c1HoleSts_getD`,
`c1HoleRows_getD`), and the left block of a station row read off its multiples (`holeRowsL_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Lists -/

theorem append_one_getD {X : Type} {m : ℕ} (x : X) (g : Fin m → X) (ys : List X) (d : X)
    (hg : ∀ j : Fin m, g j = ys.getD j d) (j : Fin (1 + m)) :
    Fin.append (fun _ : Fin 1 => x) g j = (x :: ys).getD j d := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    simp [Fin.val_castAdd]
  · rw [Fin.append_right, hg i]
    simp only [Fin.val_natAdd]
    rw [show 1 + (i : ℕ) = (i : ℕ) + 1 by omega]
    rfl

theorem append_zero_getD {X : Type} {m : ℕ} (f : Fin 0 → X) (g : Fin m → X) (ys : List X) (d : X)
    (hg : ∀ j : Fin m, g j = ys.getD j d) (j : Fin (0 + m)) : Fin.append f g j = ys.getD j d := by
  refine Fin.addCases (fun i => Fin.elim0 i) (fun i => ?_) j
  rw [Fin.append_right, hg i]
  simp only [Fin.val_natAdd, Nat.zero_add]

theorem getD_getD_map {X : Type} (xs : List (Option X)) (c : X) (j : ℕ) :
    (xs.getD j none).getD c = (xs.map fun o => o.getD c).getD j c := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
      cases j with
      | zero => rfl
      | succ j => exact ih j

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

/-- The left block of the numbered front of an arrangement of a code is that of its reduced items. -/
theorem leftOf_eq_rO_of_rel : ∀ (ρ : H) (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (rl : List 𝐈) (tl : 𝐓𝐥),
    C1Rel T hreaders ρ l t lab rl tl → ∀ c, M.leftOf (T.selWord readers hreaders ((decodeArr S l t).2.2.tsel lab)
          ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ)) c = rO T hreaders tl ρ c rl
  | ρ, [], t, lab, rl, tl, h => by
      obtain ⟨rfl, rfl⟩ := h
      exact fun c => rfl
  | ρ, .hole u v _ _ :: l, t, lab, rl, tl, h => by
      obtain ⟨rl', rfl, h'⟩ := h
      have ih2 := leftOf_eq_rO_of_rel ρ l t lab.2.2 rl' tl h'
      intro c
      change M.leftOf (T.selWord readers hreaders (lab.2.1.2.1 ++ (decodeArr S l t).2.2.tsel lab.2.2)
        ((wordPerm T.σ (v ++ (decodeArr S l t).2.1))⁻¹ * ρ)) c =
        (rO T hreaders tl ρ c rl').bind (M.leftOf (T.selWord readers hreaders lab.2.1.2.1
          ((wordPerm T.σ v)⁻¹ * ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ))))
      rw [T.selWord_append readers hreaders _ _ _ ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ)
        (by rw [lab.2.1.2.2]; exact wordPerm_mul_inv_append T v _ ρ),
        MoritaLines.leftOf_append, ih2 c, inv_wordPerm_append_mul]
  | ρ, .leg ws _ :: l, t, lab, rl, tl, h => by
      obtain ⟨rl', rfl, h'⟩ := h
      obtain ⟨-, e2⟩ := rPort_rPerm_of_rel T hreaders ρ l t lab.2.2 rl' tl h'
      have ih2 := leftOf_eq_rO_of_rel ρ l t lab.2.2 rl' tl h'
      intro c
      change M.leftOf (T.selWord readers hreaders (lab.2.1.2.1 ++ (decodeArr S l t).2.2.tsel lab.2.2)
        ((wordPerm T.σ (idW ws ++ (decodeArr S l t).2.1))⁻¹ * ρ)) c =
        (rO T hreaders tl ρ c rl').bind (M.leftOf (T.selWord readers hreaders lab.2.1.2.1
          ((wordPerm T.σ (idW ws))⁻¹ * ((rPerm T tl rl')⁻¹ * ρ))))
      rw [T.selWord_append readers hreaders _ _ _ ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ)
        (by rw [lab.2.1.2.2]; exact wordPerm_mul_inv_append T (idW ws) _ ρ),
        MoritaLines.leftOf_append, ih2 c, inv_wordPerm_append_mul, e2]

/-- The station rows of the discs of an arrangement of a code, from the left, as a list. -/
def holeRowsL (ρ : H) : (l : List (ArrItem n)) → (t : List (List (Fin n))) →
    (decodeArr S l t).2.2.Local readers R.Perms → (decodeArr S l t).2.2.Filling readers R.Perms →
      List (Fin M.blocks → M.PRow)
  | [], _, _, _ => []
  | .hole _ _ _ _ :: l, t, lab, x =>
      (fun b => stationRow ML T mat A readers hreaders (leftLift T.σ (decodeArr S l t).2.1 ρ) x.1.1 x.1.2
          lab.2.1.2.1 lab.2.1.2.2 b) :: holeRowsL ρ l t lab.2.2 x.2
  | .leg _ _ :: l, t, lab, x => holeRowsL ρ l t lab.2.2 x.2

theorem c1HoleRows_getD (ρ : H) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (x : (decodeArr S l t).2.2.Filling readers R.Perms)
    (j : Fin (decodeArr S l t).2.2.holes),
    c1HoleRows ML T mat A hreaders ρ l t lab x j = (holeRowsL ML T mat A hreaders ρ l t lab x).getD j (fun _ => 0)
  | [], _, _, _, j => Fin.elim0 j
  | .hole _ _ _ _ :: l, t, lab, x, j =>
      append_one_getD _ _ _ _ (fun j' => c1HoleRows_getD ρ l t lab.2.2 x.2 j') j
  | .leg _ _ :: l, t, lab, x, j =>
      append_zero_getD _ _ _ _ (fun j' => c1HoleRows_getD ρ l t lab.2.2 x.2 j') j

theorem c1HoleSts_getD (ρ : H) (c : Fin M.blocks) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (j : Fin (decodeArr S l t).2.2.holes),
    c1HoleSts T hreaders ρ c l t lab j =
      ((holeStates T hreaders (c1RTailOf l t lab) ρ c (c1RItems (M := M) T hreaders ρ l t lab)).getD j none).getD c
  | [], _, _, j => Fin.elim0 j
  | .hole _ _ _ _ :: l, t, lab, j => by
      rw [getD_getD_map]
      refine (append_one_getD _ _ ((holeStates T hreaders (c1RTailOf l t lab.2.2) ρ c
        (c1RItems (M := M) T hreaders ρ l t lab.2.2)).map fun o => o.getD c) c (fun j' => ?_) j).trans ?_
      · rw [c1HoleSts_getD ρ c l t lab.2.2 j', getD_getD_map]
      · rw [show M.leftOf (T.selWord readers hreaders ((decodeArr S l t).2.2.tsel lab.2.2)
            (leftLift T.σ (decodeArr S l t).2.1 ρ)) c = _ from
          leftOf_eq_rO_of_rel T hreaders ρ l t lab.2.2 _ _ (c1Rel_canon T hreaders ρ l t lab.2.2) c]
        rfl
  | .leg _ _ :: l, t, lab, j => by
      rw [getD_getD_map]
      refine append_zero_getD _ _ ((holeStates T hreaders (c1RTailOf l t lab.2.2) ρ c
        (c1RItems (M := M) T hreaders ρ l t lab.2.2)).map fun o => o.getD c) c (fun j' => ?_) j
      rw [c1HoleSts_getD ρ c l t lab.2.2 j', getD_getD_map]

/-- **The left block of a multiple of a station row of a disc is the left block of its numbered front** (the map of
the left blocks of its hole in the reduced items). -/
theorem holeRowsL_block (ρ : H) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (x : (decodeArr S l t).2.2.Filling readers R.Perms)
    (i : ℕ) (b : Fin M.blocks) (a : L.K) (w : M.PRow),
    (holeRowsL ML T mat A hreaders ρ l t lab x).getD i (fun _ => 0) b ≠ 0 → a ≠ 0 →
      (holeRowsL ML T mat A hreaders ρ l t lab x).getD i (fun _ => 0) b = a • w →
        rowBlock w = (holeOmR (c1RItems (M := M) T hreaders ρ l t lab)).getD i (fun _ => none) b
  | [], _, _, _, _, _, _, _, hne, _, _ => absurd rfl hne
  | .hole _ _ _ _ :: _, _, _, _, 0, b, a, w, hne, ha, he =>
      rowBlock_of_eq_smul ML _ _ _ b hne a ha w he
  | .hole _ _ _ _ :: l, t, lab, x, i + 1, b, a, w, hne, ha, he =>
      holeRowsL_block ρ l t lab.2.2 x.2 i b a w hne ha he
  | .leg _ _ :: l, t, lab, x, i, b, a, w, hne, ha, he =>
      holeRowsL_block ρ l t lab.2.2 x.2 i b a w hne ha he

/-! ## Items with the lists and left blocks of their holes set -/

theorem holeCountR_c1RItems (ρ : H) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms),
    holeCountR (c1RItems (M := M) T hreaders ρ l t lab) = (decodeArr S l t).2.2.holes
  | [], _, _ => rfl
  | .hole _ _ _ _ :: l, t, lab => by
      change 1 + holeCountR (c1RItems (M := M) T hreaders ρ l t lab.2.2) = 1 + (decodeArr S l t).2.2.holes
      rw [holeCountR_c1RItems ρ l t lab.2.2]
  | .leg _ _ :: l, t, lab => by
      change 0 + holeCountR (c1RItems (M := M) T hreaders ρ l t lab.2.2) = 0 + (decodeArr S l t).2.2.holes
      rw [holeCountR_c1RItems ρ l t lab.2.2]

omit [Group H] in
theorem setHolesF_setHolesF (f g : ℕ → R.Perms × (Fin M.blocks → Option (Fin M.blocks))) :
    ∀ (m m' : ℕ) (rl : List 𝐈), setHolesF f m (setHolesF g m' rl) = setHolesF f m rl
  | _, _, [] => rfl
  | m, m', .hole _ _ _ _ :: l => by
      simp only [setHolesF, setHolesF_setHolesF f g (m + 1) (m' + 1) l]
  | m, m', .leg _ _ _ :: l => by
      simp only [setHolesF, setHolesF_setHolesF f g m m' l]

/-- **Items and the items with new lists and left blocks at their holes differ only in the left blocks**, when the
lists are the same and the left blocks agree at the stations of the holes. -/
theorem omEq_setHolesF (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) (f : ℕ → R.Perms × (Fin M.blocks → Option (Fin M.blocks))) :
    ∀ (m : ℕ) (rl : List 𝐈), (∀ i, i < holeCountR rl → (holeGR rl).getD i 1 = (f (m + i)).1) →
      (∀ i, i < holeCountR rl → ∀ b, (holeStates T hreaders tl ρ c rl).getD i none = some b →
        (holeOmR rl).getD i (fun _ => none) b = (f (m + i)).2 b) →
      OmEq T hreaders tl ρ c rl (setHolesF f m rl)
  | _, [], _, _ => trivial
  | m, .hole u pf g om :: l, hg, ho => by
      refine ⟨rfl, rfl, ?_, fun b hb => ?_, omEq_setHolesF tl ρ c f (m + 1) l (fun i hi => ?_) (fun i hi b hb => ?_)⟩
      · have := hg 0 (by simp [holeCountR])
        simpa [holeGR] using this
      · have := ho 0 (by simp [holeCountR]) b (by simpa [holeStates] using hb)
        simpa [holeOmR] using this
      · have := hg (i + 1) (by simp only [holeCountR]; omega)
        simpa [holeGR, show m + (i + 1) = m + 1 + i by omega] using this
      · have := ho (i + 1) (by simp only [holeCountR]; omega) b (by simpa [holeStates] using hb)
        simpa [holeOmR, show m + (i + 1) = m + 1 + i by omega] using this
  | m, .leg ws lab tw :: l, hg, ho => by
      refine ⟨rfl, omEq_setHolesF tl ρ c f m l (fun i hi => ?_) (fun i hi b hb => ?_)⟩
      · exact hg i (by simp only [holeCountR]; omega)
      · exact ho i (by simp only [holeCountR]; omega) b hb

/-- As `omEq_setHolesF`, with the left blocks agreeing at the stations of the holes of the new items. -/
theorem omEq'_setHolesF (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) (f : ℕ → R.Perms × (Fin M.blocks → Option (Fin M.blocks))) :
    ∀ (m : ℕ) (rl : List 𝐈), (∀ i, i < holeCountR rl → (holeGR rl).getD i 1 = (f (m + i)).1) →
      (∀ i, i < holeCountR rl → ∀ b, (holeStates T hreaders tl ρ c (setHolesF f m rl)).getD i none = some b →
        (holeOmR rl).getD i (fun _ => none) b = (f (m + i)).2 b) →
      OmEq' T hreaders tl ρ c rl (setHolesF f m rl)
  | _, [], _, _ => trivial
  | m, .hole u pf g om :: l, hg, ho => by
      refine ⟨rfl, rfl, ?_, fun b hb => ?_, omEq'_setHolesF tl ρ c f (m + 1) l (fun i hi => ?_) (fun i hi b hb => ?_)⟩
      · have := hg 0 (by simp [holeCountR])
        simpa [holeGR] using this
      · have := ho 0 (by simp [holeCountR]) b (by simpa [holeStates, setHolesF] using hb)
        simpa [holeOmR] using this
      · have := hg (i + 1) (by simp only [holeCountR]; omega)
        simpa [holeGR, show m + (i + 1) = m + 1 + i by omega] using this
      · have := ho (i + 1) (by simp only [holeCountR]; omega) b (by simpa [holeStates, setHolesF] using hb)
        simpa [holeOmR, show m + (i + 1) = m + 1 + i by omega] using this
  | m, .leg ws lab tw :: l, hg, ho => by
      refine ⟨rfl, omEq'_setHolesF tl ρ c f m l (fun i hi => ?_) (fun i hi b hb => ?_)⟩
      · exact hg i (by simp only [holeCountR]; omega)
      · exact ho i (by simp only [holeCountR]; omega) b (by simpa [holeStates, setHolesF] using hb)

theorem sigma_domDomCongr {a : ℕ} (f : MultilinearMap (RingHom.id L.K) (fun _ : Fin a => M.PRow) M.PRow)
    (X : C1Maps M) (h : (⟨a, f⟩ : C1Maps M) = X) (e : X.1 = a) : f = X.2.domDomCongr (finCongr e) := by
  subst h
  ext x
  rfl

end Lifted

end SymPlGH.Paper.Section14Record
