module

public import SymPlGH.Paper.Section14PlusDiscLetterMapApartNodes
public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-!
# Placing the cups of blocks preserves disjointness of the windowed lookup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}


/-- A piece may split, but the parts remain disjoint and each part refines the old domain. -/
def EntryRefines (extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop) (e : LetterEntry) (L : List LetterEntry) : Prop :=
  L.Pairwise (CoverApart extCov) ∧ ∀ b ∈ L, ∀ x, entryCovers extCov b x → entryCovers extCov e x

theorem entryRefines_one {e b : LetterEntry} (h : b.2.2.2 = e.2.2.2) :
    EntryRefines extCov e [b] := by
  refine ⟨by simp, ?_⟩
  intro b' hb'
  rw [List.mem_singleton.mp hb']
  exact fun x => (entryCovers_congr extCov h x).mp

theorem entryRefines_two {e b c : LetterEntry} {u : ℕ} {ls : List ℕ} {lo k : ℕ} {hi : Option ℕ}
    (he : ∀ x, entryCovers extCov e x ↔ u ≤ x.1 ∧
      ∃ g, identsLetter ls (x.1 - u) x.2 = some g ∧ winOK lo hi g = true)
    (hb : ∀ x, entryCovers extCov b x ↔ u ≤ x.1 ∧
      ∃ g, identsLetter ls (x.1 - u) x.2 = some g ∧
        winOK lo (some ((hi.map fun h => min h k).getD k)) g = true)
    (hc : ∀ x, entryCovers extCov c x ↔ u ≤ x.1 ∧
      ∃ g, identsLetter ls (x.1 - u) x.2 = some g ∧ winOK (max lo k) hi g = true) :
    EntryRefines extCov e [b,c] := by
  refine ⟨List.pairwise_cons.mpr ⟨?_, by simp⟩, ?_⟩
  · intro z hz x hx
    obtain rfl := List.mem_singleton.mp hz
    obtain ⟨_, g, hg, hw⟩ := (hb x).mp hx.1
    obtain ⟨_, f, hf, hv⟩ := (hc x).mp hx.2
    have : g = f := Option.some.inj (hg.symm.trans hf)
    cases hi <;> simp [winOK] at hw hv <;> omega
  · intro z hz x hx
    apply (he x).mpr
    rcases List.mem_cons.mp hz with rfl | hz
    · obtain ⟨ho, g, hg, hw⟩ := (hb x).mp hx
      exact ⟨ho, g, hg, by cases hi <;> simp [winOK] at hw ⊢ <;> omega⟩
    · obtain rfl := List.mem_singleton.mp hz
      obtain ⟨ho, g, hg, hw⟩ := (hc x).mp hx
      exact ⟨ho, g, hg, by cases hi <;> simp [winOK] at hw ⊢ <;> omega⟩

variable {P : PlusData} (Kd : Kinds Letter (Section14Composite.Piece P))
local notation "𝐒" => insEnt Kd isDiscL splitAtL cutAtL

theorem insEnt_refines (d : Disc Letter (Section14Composite.Piece P)) (n : ℕ) (X : Word) (e : LetterEntry) :
    EntryRefines extCov e (𝐒 d n X e) := by
  rcases e with ⟨p, w, q, o, t⟩
  cases t <;> simp only [insEnt, isDiscL, ↓reduceIte, Bool.false_eq_true]
  case front ls off lo hi =>
    cases Disc.insCut Kd d n X (p ++ q) with
    | none => exact entryRefines_one rfl
    | some k =>
      simp only [Option.bind, cutAtL]
      exact entryRefines_two (u := o) (ls := ls) (lo := lo) (hi := hi) (k := k - off)
        (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  case idents ls lo hi =>
    cases Disc.insId Kd d n X (p ++ q) with
    | none => exact entryRefines_one rfl
    | some s =>
      simp only [splitAtL]
      have hm : max lo (lo + s.2.2) = lo + s.2.2 := max_eq_right (Nat.le_add_right _ _)
      refine entryRefines_two (u := o) (ls := ls) (lo := lo) (hi := hi) (k := lo + s.2.2)
        (fun _ => Iff.rfl) (fun _ => Iff.rfl) ?_
      intro x
      rw [hm]
      rfl
  all_goals cases Disc.insId Kd d n X (p ++ q) <;> exact entryRefines_one rfl

theorem insEnt_apart (d : Disc Letter (Section14Composite.Piece P)) (n : ℕ) (X : Word) {es : List LetterEntry}
    (hap : es.Pairwise (CoverApart extCov)) :
    (es.flatMap (𝐒 d n X)).Pairwise (CoverApart extCov) := by
  refine List.pairwise_flatMap.mpr ⟨fun e _ => (insEnt_refines Kd d n X e).1, hap.imp ?_⟩
  intro a b hab x hx y hy z hz
  exact hab z ⟨(insEnt_refines Kd d n X a).2 x hx z hz.1, (insEnt_refines Kd d n X b).2 y hy z hz.2⟩

variable (kf : ℕ → List Step × ℕ × LetterPart) {lo len : ℕ}

/-- An entry that is old (covering letters in `[lo, lo + len)`) or the new bend of a block before `m`. -/
def OldOrWindow (m : ℕ) (e : LetterEntry) : Prop :=
  (∀ x, entryCovers extCov e x → lo ≤ x.1 ∧ x.1 < lo + len) ∨ ∃ j < m, ∀ x, entryCovers extCov e x → keyCovers extCov (kf j) x

theorem insCupsEL_aux (hkf : ∀ j j', j < j' → ∀ x, ¬ (keyCovers extCov (kf j) x ∧ keyCovers extCov (kf j') x))
    (hsep : ∀ j x, keyCovers extCov (kf j) x → ¬ (lo ≤ x.1 ∧ x.1 < lo + len)) :
    ∀ (Xs : List Word) (d : Disc Letter (Section14Composite.Piece P)) (n m : ℕ) (acc : List LetterEntry),
    acc.Pairwise (CoverApart extCov) → (∀ e ∈ acc, OldOrWindow (extCov := extCov) kf (lo := lo) (len := len) m e) →
    (insCupsEL Kd isDiscL splitAtL cutAtL d n Xs (fun j => kf (m + j)) acc).Pairwise (CoverApart extCov) ∧
      ∀ e ∈ insCupsEL Kd isDiscL splitAtL cutAtL d n Xs (fun j => kf (m + j)) acc,
        OldOrWindow (extCov := extCov) kf (lo := lo) (len := len) (m + Xs.length) e
  | [], d, n, m, acc, hp, ho => by simpa [insCupsEL] using And.intro hp ho
  | X :: Xs, d, n, m, acc, hp, ho => by
      have hacc : (insEL Kd isDiscL splitAtL cutAtL d n X (kf m) acc).Pairwise (CoverApart extCov) ∧
          ∀ e ∈ insEL Kd isDiscL splitAtL cutAtL d n X (kf m) acc, OldOrWindow (extCov := extCov) kf (lo := lo) (len := len) (m + 1) e := by
        refine ⟨?_, ?_⟩
        · unfold insEL
          refine List.pairwise_cons.mpr ⟨fun b hb x hx => ?_, ?_⟩
          · obtain ⟨b', hb', hpart⟩ := List.mem_flatMap.mp hb
            have h1 : keyCovers extCov (kf m) x := hx.1
            have h2 : entryCovers extCov b' x := (insEnt_refines Kd d n X b').2 b hpart x hx.2
            rcases ho b' hb' with hold | ⟨j, hj, hkj⟩
            · exact hsep m x h1 (hold x h2)
            · exact hkf j m hj x ⟨hkj x h2, h1⟩
          · exact insEnt_apart Kd d n X hp
        · intro e he
          unfold insEL at he
          rcases List.mem_cons.mp he with rfl | he
          · exact Or.inr ⟨m, by omega, fun _ h => h⟩
          · obtain ⟨b', hb', hpart⟩ := List.mem_flatMap.mp he
            rcases ho b' hb' with hold | ⟨j, hj, hkj⟩
            · exact Or.inl fun x hx => hold x ((insEnt_refines Kd d n X b').2 e hpart x hx)
            · exact Or.inr ⟨j, by omega, fun x hx => hkj x ((insEnt_refines Kd d n X b').2 e hpart x hx)⟩
      have := insCupsEL_aux hkf hsep Xs (d.insertCup Kd n X) (n + X.length) (m + 1) _ hacc.1 hacc.2
      simp only [insCupsEL, List.length_cons]
      have e1 : (fun j => kf (m + (j + 1))) = (fun j => kf (m + 1 + j)) := by funext j; congr 1; omega
      rw [e1]
      refine ⟨this.1, fun e he => ?_⟩
      have := this.2 e he
      rwa [show m + 1 + Xs.length = m + (Xs.length + 1) by omega] at this

/-- **Placing the cups of blocks keeps a list apart**, when the keys of the new bends cover letters in an interval
disjoint from the interval of the old entries and are pairwise apart. -/
theorem InvL.insCupsEL {es : List LetterEntry} (d : Disc Letter (Section14Composite.Piece P)) (n : ℕ) (Xs : List Word)
    {lo' len' : ℕ} (h : InvL extCov es lo len)
    (hin : ∀ j x, keyCovers extCov (kf j) x → lo' ≤ x.1 ∧ x.1 < lo' + len')
    (hkf : ∀ j j', j < j' → ∀ x, ¬ (keyCovers extCov (kf j) x ∧ keyCovers extCov (kf j') x))
    (hsep : lo + len ≤ lo' ∨ lo' + len' ≤ lo) {LO LEN : ℕ} (h₁ : LO ≤ lo ∧ lo + len ≤ LO + LEN)
    (h₂ : LO ≤ lo' ∧ lo' + len' ≤ LO + LEN) :
    InvL extCov (Section14Composite.insCupsEL Kd isDiscL splitAtL cutAtL d n Xs kf es) LO LEN := by
  have hs : ∀ j x, keyCovers extCov (kf j) x → ¬ (lo ≤ x.1 ∧ x.1 < lo + len) := fun j x hx h' => by
    have := hin j x hx; omega
  have := insCupsEL_aux Kd kf hkf hs Xs d n 0 es h.1 (fun e he => Or.inl (h.2 e he))
  simp only [Nat.zero_add] at this
  refine ⟨this.1, fun e he x hx => ?_⟩
  rcases this.2 e he with hold | ⟨j, -, hkj⟩
  · have := hold x hx; omega
  · have := hin j x (hkj x hx); omega

end SymPlGH.Paper.Section14Composite
