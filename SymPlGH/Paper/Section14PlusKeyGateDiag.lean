module
public import SymPlGH.Paper.Section14PlusKeyGateDecode
public import SymPlGH.Paper.Section14WrapCrossBandRows
public import SymPlGH.Paper.Section14PlusKeyDiscWrap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hr : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {ι : Type} (fa fb : ι → Fin n)

abbrev gateSlotMoved (φ : R.Perms) (l : H) (a : Fin n) (i : Fin (readers a)) : ℕ :=
  (R.readerAct φ⁻¹ (T.lo l a) (finCongr (hr l a).symm i)).val

/-- The two ends of every selected letter at the successive right lifts of the key. -/
def GateSlotDiag (φ : R.Perms) (w : List (Fin n)) : TSel readers → TSel readers → H → Prop
  | [], [], _ => True
  | ⟨a,i⟩ :: tL, ⟨d,j⟩ :: tR, ρ =>
    let l := leftLift T.σ [a] (leftLift T.σ ((TSel.letters tL ++ (w ++ TSel.letters tR.reverse)) ++ [d]) ρ)
    gateSlotMoved T readers hr φ l a i = j.val ∧
      GateSlotDiag φ w tL tR (leftLift T.σ [d] ρ)
  | _, _, _ => False

theorem gateSlotDiag_iff_moved (φ : R.Perms) (w : List (Fin n)) :
    ∀ (xs : List ι) (tL tR : TSel readers) (ρ : H), TSel.letters tL = bandLeftW fa xs → tR.letters = xs.map fb →
    (GateSlotDiag T readers hr φ w tL tR ρ ↔
      ∀ k < xs.length, (bandLeftMoved T readers hr fa fb φ w xs tL tR ρ).pos k = tR.pos k)
  | [], [], [], _, _, _ => by simp [GateSlotDiag]
  | [], _::_, _, _, hL, _ => by cases hL
  | [], _, _::_, _, _, hR => by cases hR
  | _::_, [], _, _, hL, _ => by cases hL
  | _::_, _, [], _, _, hR => by cases hR
  | x::xs, ⟨a,i⟩::tL, ⟨d,j⟩::tR, ρ, hL, hR => by
    obtain ⟨ha, hl⟩ := List.cons.inj hL
    obtain ⟨hd, hr'⟩ := List.cons.inj hR
    change a = fa x at ha
    change d = fb x at hd
    subst a d
    have hv : TSel.letters tR.reverse = bandRightW fb xs := by
      rw [bandRightW_eq_reverse, ← hr']
      exact List.map_reverse
    change TSel.letters tL = bandLeftW fa xs at hl
    rw [GateSlotDiag]
    dsimp only
    rw [hl, hv, gateSlotDiag_iff_moved φ w xs tL tR (leftLift T.σ [fb x] ρ) hl hr']
    constructor
    · rintro ⟨h0, h⟩ (_|k) hk
      · exact h0
      · exact h k (Nat.lt_of_succ_lt_succ hk)
    · intro h
      exact ⟨h 0 (Nat.zero_lt_succ _), fun k hk => h (k+1) (Nat.succ_lt_succ hk)⟩

private theorem gateSlotLift_eq (φ : R.Perms) (a : Fin n) (i : Fin (readers a)) (j : ℕ)
    {l l' : H} (hl : l = l') :
    ((R.readerAct φ⁻¹ (T.lo l a) (finCongr (hr l a).symm i)).val = j) =
    ((R.readerAct φ⁻¹ (T.lo l' a) (finCongr (hr l' a).symm i)).val = j) := by subst hl; rfl

theorem gateSlotDiag_of_front (φ : R.Perms) (w : List (Fin n)) :
    ∀ (xs : List ι) (fL fR : ℕ → ∀ a, Fin (readers a)) (ρ : H),
    (∀ k x, xs[k]? = some x →
      let l := leftLift T.σ ((xs.drop k).map fa) (leftLift T.σ (w ++ bandRightW fb xs) ρ)
      (R.readerAct φ⁻¹ (T.lo l (fa x)) (finCongr (hr l (fa x)).symm (fL k (fa x)))).val =
        (fR k (fb x)).val) →
    GateSlotDiag T readers hr φ w (frontOfNums (xs.map fa) fL) (frontOfNums (xs.map fb) fR) ρ
  | [], _, _, _, _ => trivial
  | x :: xs, fL, fR, ρ, h => by
    rw [List.map_cons, List.map_cons, frontOfNums, frontOfNums, GateSlotDiag]
    dsimp only
    constructor
    · have hv : TSel.letters (frontOfNums (xs.map fb) (fun k => fR (k+1))).reverse = bandRightW fb xs := by
        rw [bandRightW_eq_reverse, TSel.letters, List.map_reverse, ← TSel.letters, frontOfNums_letters]
      have h0 := h 0 x rfl
      dsimp only at h0
      rw [hv,frontOfNums_letters]
      rwa [gateSlotLift_eq T readers hr _ _ _ _ (show
        leftLift T.σ (((x :: xs).drop 0).map fa) (leftLift T.σ (w ++ bandRightW fb (x :: xs)) ρ) =
          leftLift T.σ [fa x] (leftLift T.σ ((bandLeftW fa xs ++ (w ++ bandRightW fb xs)) ++ [fb x]) ρ) by
            simp only [List.drop_zero, List.map_cons, bandLeftW, bandRightW, ← leftLift_append,
              List.append_assoc, List.cons_append, List.nil_append])] at h0
    · apply gateSlotDiag_of_front φ w xs _ _ (leftLift T.σ [fb x] ρ)
      intro k b hb
      have hs := h (k+1) b hb
      dsimp only at hs ⊢
      rwa [gateSlotLift_eq T readers hr _ _ _ _ (show
        leftLift T.σ (((x :: xs).drop (k + 1)).map fa) (leftLift T.σ (w ++ bandRightW fb (x :: xs)) ρ) =
          leftLift T.σ ((xs.drop k).map fa) (leftLift T.σ (w ++ bandRightW fb xs) (leftLift T.σ [fb x] ρ)) by
            simp only [List.drop_succ_cons, bandRightW, ← List.append_assoc, leftLift_append])] at hs

theorem gateSlotDiag_of_slots (φ : R.Perms) (w : List (Fin n))
    (x : ι) (xs : List ι) (i : Fin (readers (fa x))) (j : Fin (readers (fb x)))
    (tL tR : TSel readers) (ρ : H)
    (htL : tL.letters = bandLeftW fa xs) (htR : tR.letters = xs.map fb)
    (ns : ℕ → ℕ) (oL oR : ℕ → Option ℕ)
    (h0 : ns 0 = (T.moveSel readers hr φ⁻¹
      (leftLift T.σ [fa x] (leftLift T.σ ((bandLeftW fa xs ++ (w ++ bandRightW fb xs)) ++ [fb x]) ρ))
      [⟨fa x,i⟩]).pos 0)
    (hj : ns 0 = j.val)
    (hoL : ∀ k < xs.length, oL k = some (ns (k+1)))
    (hm : ∀ k < xs.length, oL k = none ∨ oL k = some
      ((bandLeftMoved T readers hr fa fb φ w xs tL tR (leftLift T.σ [fb x] ρ)).pos k))
    (hoR : ∀ k < xs.length, oR k = some (ns (xs.length - k)))
    (hmR : ∀ k < xs.length, oR k = none ∨ oR k = some (TSel.pos tR.reverse k)) :
    GateSlotDiag T readers hr φ w (⟨fa x,i⟩ :: tL) (⟨fb x,j⟩ :: tR) ρ := by
  have hv : TSel.letters tR.reverse = bandRightW fb xs := by
    rw [bandRightW_eq_reverse, ← htR]
    exact List.map_reverse
  rw [GateSlotDiag]
  dsimp only
  rw [htL,hv]
  refine ⟨h0.symm.trans hj, (gateSlotDiag_iff_moved T readers hr fa fb φ w xs tL tR _ htL htR).mpr ?_⟩
  intro k hk
  have hright : ns (k+1) = tR.pos k := by
    have he : tR.length = xs.length := by
      simpa only [TSel.letters, List.length_map] using congrArg List.length htR
    have hk' : xs.length - 1 - k < xs.length := by omega
    rcases hmR _ hk' with hn | hs
    · rw [hoR _ hk'] at hn
      cases hn
    · have hv' := Option.some.inj ((hoR _ hk').symm.trans hs)
      rw [show xs.length - (xs.length - 1 - k) = k+1 by omega] at hv'
      refine hv'.trans ?_
      unfold TSel.pos
      rw [List.getElem?_reverse (by omega), he, show xs.length - 1 - (xs.length - 1 - k) = k by omega]
  rcases hm k hk with hn | hs
  · rw [hoL k hk] at hn
    cases hn
  · exact (Option.some.inj (hs.symm.trans (hoL k hk))).trans hright

namespace GateValue
variable {T : LiftedLetters R n H} {S : CouponSignature n} {C : GateData T S}
  {M : MoritaLines R C.laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {p v w : List (Fin n)} {a d : Fin n} {i : Fin (C.readers a)} {j : Fin (C.readers d)}
  {φ : R.Perms} {ρ : H} {κ : H} {tL tR : TSel C.readers}

theorem Rep.letterMap_eq_of_slotDiag (G : Rep C p ([a] ++ (v ++ [d])))
    (hk : κ = wordPerm T.σ (TSel.letters tL ++ (w ++ TSel.letters tR.reverse)))
    (h : GateSlotDiag T C.readers C.hr φ w (⟨a,i⟩ :: tL) (⟨d,j⟩ :: tR) ρ)
    (c : Fin M.blocks) :
    G.letterMap ML j κ φ (ρ,c) = G.stage ML i j (TSel.letters tL ++ (w ++ TSel.letters tR.reverse)) φ (ρ,c) :=
  G.letterMap_eq_of_diag ML i j κ φ _ ρ hk h.1 c

end GateValue

end SymPlGH.Paper.StepsDiscs
