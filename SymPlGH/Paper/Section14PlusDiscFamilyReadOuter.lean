module

public import SymPlGH.Paper.Section14PlusDiscRotExt
public import SymPlGH.Paper.Section14PlusDiscFamilyRotReadId
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLocOffset

/-!
# Reading a letter of a seated disc through a longer outer path

The paths may be split between the outer and inner fields of the entry in any way.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {C D : CExpr P.R.signature} {pre : List Step} {o : ℕ}
  {f g : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {e e' : LetterEntry} {x y : ℕ × ℕ}

private theorem readShift {A : ℕ → List ((ℕ × ℕ) × Bool)}
    (hA : ∀ t, A t = (A 0).map (shiftLB t)) {b k : ℕ}
    (h : (A b)[k]?.map Prod.fst = some y) :
    (A (o + b))[k]?.map Prod.fst = some (o + y.1,y.2) := by
  rw [hA b, List.getElem?_map, Option.map_map] at h
  rw [hA (o + b), List.getElem?_map, Option.map_map]
  cases he : (A 0)[k]? with
  | none => simp [he] at h
  | some t =>
    rw [he, Option.map_some, Option.some.injEq] at h
    subst y
    simp [shiftLB, shiftL, Nat.add_left_comm]

/-- Translate a successful lookup on the inner expression to the absolute coordinates. -/
theorem letterAtEntry_lift (W : WordProgram)
    (hfg : ∀ b oT tag args a z, f b oT tag args a = some z →
      g (o + b) oT tag args a = some (o + z.1,z.2))
    (hd : compressedSub C pre = some D) (ho : compressedBase C pre 0 = o)
    (hp : e'.1 ++ e'.2.2.1 = pre ++ (e.1 ++ e.2.2.1))
    (hk : e'.2.2.2 = e.2.2.2)
    (h : letterAtEntry W D f e x = some y) :
    letterAtEntry W C g e' x = some (o + y.1,y.2) := by
  have hb : compressedBase C (e'.1 ++ e'.2.2.1) 0 = o + compressedBase D (e.1 ++ e.2.2.1) 0 := by
    rw [hp, compressedBase_append_of _ _ _ _ _ hd, ho]
    exact compressedBase_add D _ o 0
  have hs : compressedSub C (e'.1 ++ e'.2.2.1) = compressedSub D (e.1 ++ e.2.2.1) := by
    rw [hp, compressedSub_append_bind, hd]; rfl
  simp only [letterAtEntry, hb, hs, hk] at h ⊢
  rcases e with ⟨p,w,q,t,k⟩
  cases k <;> simp only at h ⊢
  case ext => exact hfg _ _ _ _ _ _ h
  case loc =>
    split at h
    · rename_i hc
      rw [Option.some.injEq] at h
      rw [← h, ite_eq_left hc, Nat.add_assoc]
    · contradiction
  case cup =>
    split at h
    · rename_i hc
      rw [Option.some.injEq] at h
      rw [← h, ite_eq_left hc, Nat.add_assoc]
    · contradiction
  case cups =>
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [hj, Nat.add_assoc]
  case idents ls lo hi =>
    split at h
    · rename_i ht
      cases hj : identsLetter ls (x.1 - t) x.2 with
      | none => simp [hj] at h
      | some j =>
        by_cases hw : winOK lo hi j = true
        · simp [hj, hw] at h
          rw [← h]
          simp [ht, hw, Nat.add_assoc]
        · simp [hj, hw] at h
    · contradiction
  case front ls off lo hi =>
    split at h
    · rename_i ht
      cases hj : identsLetter ls (x.1 - t) x.2 with
      | none => simp [hj] at h
      | some j =>
        by_cases hw : winOK lo hi j = true
        · cases hsub : compressedSub D (p ++ q) with
          | none => simp [hj, hsub] at h
          | some u =>
            simp only [ht, hj, hw, hsub, Option.bind, ↓reduceIte] at h ⊢
            exact readShift (runTgt_offset W u) h
        · simp [hj, hw] at h
    · contradiction
  case back ls st =>
    split at h
    · rename_i ht
      cases hj : identsLetter ls (x.1 - t) x.2 with
      | none => simp [hj] at h
      | some j =>
        cases hsub : compressedSub D (p ++ q) with
        | none => simp [hj, hsub] at h
        | some u =>
          simp only [ht, hj, hsub, Option.bind, ↓reduceIte] at h ⊢
          exact readShift (runSrc_offset W u) h
    · contradiction


theorem extMapOne_lift (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (o b oT tag : ℕ) (args : List ℕ) (a z : ℕ × ℕ)
    (h : extMapOne b oT tag args a = some z) :
    extMapAll rotateM closeM detachedM (o + b) oT tag args a = some (o + z.1,z.2) := by
  unfold extMapOne at h
  split at h
  · rename_i hh
    rw [Option.some.injEq] at h
    rw [hh.1, extMapAll_one, ← h]
    simp [extMapOne, hh.2, Nat.add_assoc]
  · contradiction

variable {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
    {ext : ExtLetterEs} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {U : ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext g C

/-- A local table seated anywhere in the root gives all the pointwise read equations. -/
theorem letterMapD'_readAt
    (hext : ∀ b oT tag args x y, g b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hfg : ∀ b oT tag args a z, f b oT tag args a = some z →
      g (o + b) oT tag args a = some (o + z.1,z.2))
    (hd : compressedSub C pre = some D) (ho : compressedBase C pre 0 = o)
    {L : List LetterEntry}
    (hL : ∀ e ∈ L, ∃ e' ∈ 𝐄, e'.1 ++ e'.2.2.1 = pre ++ (e.1 ++ e.2.2.1) ∧ e'.2.2.2 = e.2.2.2) :
    ∀ e ∈ L, ∀ x y, letterAtEntry 𝐖 D f e x = some y → U x → 𝐌 x = (o + y.1,y.2) := by
  intro e he x y hy _
  obtain ⟨e',he',hp,hk⟩ := hL e he
  exact letterMapD'_eq_of_apart Cat K r leg cands ext g hext C hap he'
    (letterAtEntry_lift 𝐖 hfg hd ho hp hk hy)

end SymPlGH.Paper.Section14Record
