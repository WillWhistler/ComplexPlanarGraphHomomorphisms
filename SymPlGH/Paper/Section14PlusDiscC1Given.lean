module

public import SymPlGH.Paper.Section14PlusDiscC1Canon
public import SymPlGH.Paper.Section14PlusDiscC1Blocks

/-!
# The pieces of a key of Rule 1 (Lemma 14.50, in the proof of Lemma 14.36)

Reduced items with the stations of their holes (`holeStates`, the left blocks of the items to the right of every hole
at the station of the arrangement), items with new lists and left blocks at their holes (`setHolesF`), and the facts
that relate the tree of the items to them: the number of discs (`c1MapRedS_rTree_fst`), the stations of items that
differ only in the left blocks at their holes (`omEq_holeStates`, `omEq_of_omEq'`), and the stations of a tree with a
nonzero map (`holeStates_ne_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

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

/-- The number of the holes of reduced items. -/
def holeCountR : List 𝐈 → ℕ
  | [] => 0
  | .hole _ _ _ _ :: l => 1 + holeCountR l
  | .leg _ _ _ :: l => 0 + holeCountR l

/-- **The number of the discs of the tree of reduced items** is the number of their holes. -/
theorem c1MapRedS_rTree_fst (tl : 𝐓𝐥) (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) : ∀ rl : List 𝐈,
    (c1MapRedS ML T mat A readers hreaders (rTree T hreaders act tl ρ h s c rl)).1 = holeCountR rl
  | [] => rfl
  | .hole _ _ _ _ :: l => by
      change 1 + (c1MapRedS ML T mat A readers hreaders (rTree T hreaders act tl ρ h s c l)).1 = _
      rw [c1MapRedS_rTree_fst tl ρ h s c l]
      rfl
  | .leg _ _ _ :: l => by
      change 0 + (c1MapRedS ML T mat A readers hreaders (rTree T hreaders act tl ρ h s c l)).1 = _
      rw [c1MapRedS_rTree_fst tl ρ h s c l]
      rfl

/-- **The stations of the holes of reduced items**, from the left: the left block of the items to the right of every
hole at the station `c`, none where there is none. -/
def holeStates (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) : List 𝐈 → List (Option (Fin M.blocks))
  | [] => []
  | .hole _ _ _ _ :: l => rO T hreaders tl ρ c l :: holeStates tl ρ c l
  | .leg _ _ _ :: l => holeStates tl ρ c l

theorem holeStates_length (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) : ∀ rl : List 𝐈,
    (holeStates T hreaders tl ρ c rl).length = holeCountR rl
  | [] => rfl
  | .hole _ _ _ _ :: l => by
      simp only [holeStates, List.length_cons, holeCountR, holeStates_length tl ρ c l]
      omega
  | .leg _ _ _ :: l => by
      simp only [holeStates, holeCountR, holeStates_length tl ρ c l]
      omega

/-- **Items with new lists and left blocks at their holes**: the hole number `m` (from the left, counted from `n`)
gets the list and the map of left blocks `f m`. -/
def setHolesF (f : ℕ → R.Perms × (Fin M.blocks → Option (Fin M.blocks))) : ℕ → List 𝐈 → List 𝐈
  | _, [] => []
  | m, .hole u pf _ _ :: l => .hole u pf (f m).1 (f m).2 :: setHolesF f (m + 1) l
  | m, .leg ws lab tw :: l => .leg ws lab tw :: setHolesF f m l

omit [Group H] in
theorem holeCountR_setHolesF (f : ℕ → R.Perms × (Fin M.blocks → Option (Fin M.blocks))) : ∀ (m : ℕ) (rl : List 𝐈),
    holeCountR (setHolesF f m rl) = holeCountR rl
  | _, [] => rfl
  | m, .hole _ _ _ _ :: l => by simp only [setHolesF, holeCountR, holeCountR_setHolesF f (m + 1) l]
  | m, .leg _ _ _ :: l => by simp only [setHolesF, holeCountR, holeCountR_setHolesF f m l]

/-- Items that differ only in the maps of the left blocks of their holes, which agree at the stations of the holes of
the second list. -/
def OmEq' (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) : List 𝐈 → List 𝐈 → Prop
  | [], [] => True
  | .hole u pf g om :: l, .hole u' pf' g' om' :: l' => u = u' ∧ pf = pf' ∧ g = g' ∧
      (∀ b, rO T hreaders tl ρ c l' = some b → om b = om' b) ∧ OmEq' tl ρ c l l'
  | .leg ws lab tw :: l, x' :: l' => x' = .leg ws lab tw ∧ OmEq' tl ρ c l l'
  | _, _ => False

theorem omEq_of_omEq' (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) : ∀ (rl rl' : List 𝐈),
    OmEq' T hreaders tl ρ c rl rl' → OmEq T hreaders tl ρ c rl rl'
  | [], [], _ => trivial
  | .hole _ _ _ _ :: l, .hole _ _ _ _ :: l', h => by
      obtain ⟨e1, e2, e3, hom, h'⟩ := h
      have ih := omEq_of_omEq' tl ρ c l l' h'
      have hr := (omEq_rTree T hreaders (fun _ g => g) tl ρ c 1 1 l l' ih).1
      exact ⟨e1, e2, e3, fun b hb => hom b (hr ▸ hb), ih⟩
  | .leg _ _ _ :: l, _ :: l', h => ⟨h.1, omEq_of_omEq' tl ρ c l l' h.2⟩
  | [], _ :: _, h => h.elim
  | .hole _ _ _ _ :: _, [], h => h.elim
  | .hole _ _ _ _ :: _, .leg _ _ _ :: _, h => h.elim
  | .leg _ _ _ :: _, [], h => h.elim

theorem omEq_holeStates (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) : ∀ (rl rl' : List 𝐈),
    OmEq T hreaders tl ρ c rl rl' → holeStates T hreaders tl ρ c rl = holeStates T hreaders tl ρ c rl'
  | [], [], _ => rfl
  | .hole _ _ _ _ :: l, .hole _ _ _ _ :: l', h => by
      obtain ⟨-, -, -, -, h'⟩ := h
      change rO T hreaders tl ρ c l :: holeStates T hreaders tl ρ c l = rO T hreaders tl ρ c l' :: _
      rw [(omEq_rTree T hreaders (fun _ g => g) tl ρ c 1 1 l l' h').1, omEq_holeStates tl ρ c l l' h']
  | .leg _ _ _ :: l, _ :: l', h => by
      obtain ⟨rfl, h'⟩ := h
      exact omEq_holeStates tl ρ c l l' h'
  | [], _ :: _, h => h.elim
  | .hole _ _ _ _ :: _, [], h => h.elim
  | .hole _ _ _ _ :: _, .leg _ _ _ :: _, h => h.elim
  | .leg _ _ _ :: _, [], h => h.elim

/-- A tensor step at a zero map on the right vanishes. -/
theorem c1CombS_snd_zero_right (u u' : List (Fin n)) (ρ s : H) (o : Option (Fin M.blocks)) (X : C1Maps M)
    {b : ℕ} : (c1CombS hsize T u u' ρ s o X ⟨b, 0⟩).2 = 0 := by
  unfold c1CombS
  cases o with
  | none => rfl
  | some c₁ =>
      ext x
      simp [MultilinearMap.domCoprod_apply]

/-- A tensor step at a zero map on the left vanishes. -/
theorem c1CombS_snd_zero_left (u u' : List (Fin n)) (ρ s : H) (o : Option (Fin M.blocks)) (Y : C1Maps M)
    {a : ℕ} : (c1CombS hsize T u u' ρ s o ⟨a, 0⟩ Y).2 = 0 := by
  unfold c1CombS
  cases o with
  | none => rfl
  | some c₁ =>
      ext x
      simp [MultilinearMap.domCoprod_apply]

/-- **Where the map of the tree of reduced items does not vanish, every hole has a station.** -/
theorem holeStates_ne_none (tl : 𝐓𝐥) (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) : ∀ rl : List 𝐈,
    (c1MapRedS ML T mat A readers hreaders (rTree T hreaders act tl ρ h s c rl)).2 ≠ 0 →
      ∀ o ∈ holeStates T hreaders tl ρ c rl, o ≠ none
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | x :: l, hne => by
      have hY : (c1MapRedS ML T mat A readers hreaders (rTree T hreaders act tl ρ h s c l)).2 ≠ 0 := by
        intro h0
        apply hne
        change (c1CombS hsize T x.port (rPort tl l) ρ s _ _ (c1MapRedS ML T mat A readers hreaders _)).2 = 0
        generalize hY : c1MapRedS ML T mat A readers hreaders (rTree T hreaders act tl ρ h s c l) = Y at h0
        obtain ⟨b, Y⟩ := Y
        change Y = 0 at h0
        rw [h0]
        exact c1CombS_snd_zero_right T x.port _ ρ s _ _
      have ih := holeStates_ne_none tl ρ h s c l hY
      cases x with
      | hole u pf g om =>
          intro o ho
          rcases List.mem_cons.mp ho with rfl | ho
          · intro h0
            apply hne
            change (c1CombS hsize T u (rPort tl l) ρ s (rO T hreaders tl ρ c l) _ _).2 = 0
            rw [h0]
            rfl
          · exact ih o ho
      | leg ws lab tw => exact ih

/-- The lists of the holes of reduced items, from the left. -/
def holeGR : List 𝐈 → List R.Perms
  | [] => []
  | .hole _ _ g _ :: l => g :: holeGR l
  | .leg _ _ _ :: l => holeGR l

/-- The maps of the left blocks of the holes of reduced items, from the left. -/
def holeOmR : List 𝐈 → List (Fin M.blocks → Option (Fin M.blocks))
  | [] => []
  | .hole _ _ _ om :: l => om :: holeOmR l
  | .leg _ _ _ :: l => holeOmR l

end Lifted

end SymPlGH.Paper.Section14Record
