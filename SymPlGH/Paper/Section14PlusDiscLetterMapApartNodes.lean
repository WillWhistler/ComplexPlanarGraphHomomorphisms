module

public import SymPlGH.Paper.Section14PlusDiscLetterMapApart
public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-!
# Placing cups keeps the entries apart (Section 14.10, Lemma 14.47)

The entries after the cups of blocks are placed (`insCupsE`) are the new bends, one per block, and the old entries at
moved positions. When the old entries are apart in an interval of leaves of `D⁺` and the keys of the new bends cover
letters in a disjoint interval, pairwise apart, the entries after placing are apart in the union (`InvL.insCupsE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-- The covered letters of a key of an entry (its path, leaf and part), read at any position. -/
def keyCovers (extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop) (k : List Step × ℕ × LetterPart) (x : ℕ × ℕ) : Prop :=
  entryCovers extCov ([], [], k) x

theorem entryCovers_key (e : LetterEntry) (x : ℕ × ℕ) :
    entryCovers extCov e x ↔ keyCovers extCov e.2.2 x := entryCovers_congr extCov rfl x

variable {P : PlusData} (Kd : Kinds Letter (Section14Composite.Piece P)) (kf : ℕ → List Step × ℕ × LetterPart)
  {lo len : ℕ}

/-- An entry that is old (covering letters in `[lo, lo + len)`) or the new bend of a block before `m`. -/
def OldOrNew (m : ℕ) (e : LetterEntry) : Prop :=
  (∀ x, entryCovers extCov e x → lo ≤ x.1 ∧ x.1 < lo + len) ∨ ∃ j < m, e.2.2 = kf j

theorem insCupsE_aux (hkf : ∀ j j', j < j' → ∀ x, ¬ (keyCovers extCov (kf j) x ∧ keyCovers extCov (kf j') x))
    (hsep : ∀ j x, keyCovers extCov (kf j) x → ¬ (lo ≤ x.1 ∧ x.1 < lo + len)) :
    ∀ (Xs : List Word) (d : Disc Letter (Section14Composite.Piece P)) (n m : ℕ) (acc : List LetterEntry),
    acc.Pairwise (CoverApart extCov) → (∀ e ∈ acc, OldOrNew (extCov := extCov) kf (lo := lo) (len := len) m e) →
    (insCupsE Kd d n Xs (fun j => kf (m + j)) acc).Pairwise (CoverApart extCov) ∧
      ∀ e ∈ insCupsE Kd d n Xs (fun j => kf (m + j)) acc,
        OldOrNew (extCov := extCov) kf (lo := lo) (len := len) (m + Xs.length) e
  | [], d, n, m, acc, hp, ho => by simpa [insCupsE] using And.intro hp ho
  | X :: Xs, d, n, m, acc, hp, ho => by
      have hacc : (insE Kd d n X (kf m) acc).Pairwise (CoverApart extCov) ∧
          ∀ e ∈ insE Kd d n X (kf m) acc, OldOrNew (extCov := extCov) kf (lo := lo) (len := len) (m + 1) e := by
        refine ⟨?_, ?_⟩
        · unfold insE
          refine List.pairwise_cons.mpr ⟨fun b hb x hx => ?_, ?_⟩
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
            have h1 : keyCovers extCov (kf m) x := hx.1
            have h2 : entryCovers extCov b' x := (entryCovers_congr extCov rfl x).mp hx.2
            rcases ho b' hb' with hold | ⟨j, hj, hkj⟩
            · exact hsep m x h1 (hold x h2)
            · rw [entryCovers_key, hkj] at h2
              exact hkf j m hj x ⟨h2, h1⟩
          · exact List.pairwise_map.mpr (hp.imp fun {a b} hab x hx =>
              hab x ⟨(entryCovers_congr extCov rfl x).mp hx.1, (entryCovers_congr extCov rfl x).mp hx.2⟩)
        · intro e he
          unfold insE at he
          rcases List.mem_cons.mp he with rfl | he
          · exact Or.inr ⟨m, by omega, rfl⟩
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp he
            rcases ho b' hb' with hold | ⟨j, hj, hkj⟩
            · exact Or.inl fun x hx => hold x ((entryCovers_congr extCov rfl x).mp hx)
            · exact Or.inr ⟨j, by omega, hkj⟩
      have := insCupsE_aux hkf hsep Xs (d.insertCup Kd n X) (n + X.length) (m + 1) _ hacc.1 hacc.2
      simp only [insCupsE, List.length_cons]
      have e1 : (fun j => kf (m + (j + 1))) = (fun j => kf (m + 1 + j)) := by funext j; congr 1; omega
      rw [e1]
      refine ⟨this.1, fun e he => ?_⟩
      have := this.2 e he
      rwa [show m + 1 + Xs.length = m + (Xs.length + 1) by omega] at this

/-- **Placing the cups of blocks keeps a list apart**, when the keys of the new bends cover letters in an interval
disjoint from the interval of the old entries and are pairwise apart. -/
theorem InvL.insCupsE {es : List LetterEntry} (d : Disc Letter (Section14Composite.Piece P)) (n : ℕ) (Xs : List Word)
    {lo' len' : ℕ} (h : InvL extCov es lo len)
    (hin : ∀ j x, keyCovers extCov (kf j) x → lo' ≤ x.1 ∧ x.1 < lo' + len')
    (hkf : ∀ j j', j < j' → ∀ x, ¬ (keyCovers extCov (kf j) x ∧ keyCovers extCov (kf j') x))
    (hsep : lo + len ≤ lo' ∨ lo' + len' ≤ lo) {LO LEN : ℕ} (h₁ : LO ≤ lo ∧ lo + len ≤ LO + LEN)
    (h₂ : LO ≤ lo' ∧ lo' + len' ≤ LO + LEN) :
    InvL extCov (Section14Composite.insCupsE Kd d n Xs kf es) LO LEN := by
  have hs : ∀ j x, keyCovers extCov (kf j) x → ¬ (lo ≤ x.1 ∧ x.1 < lo + len) := fun j x hx h' => by
    have := hin j x hx; omega
  have := insCupsE_aux Kd kf hkf hs Xs d n 0 es h.1 (fun e he => Or.inl (h.2 e he))
  simp only [Nat.zero_add] at this
  refine ⟨this.1, fun e he x hx => ?_⟩
  rcases this.2 e he with hold | ⟨j, -, hkj⟩
  · have := hold x hx; omega
  · rw [entryCovers_key, hkj] at hx
    have := hin j x hx; omega

end SymPlGH.Paper.Section14Composite
