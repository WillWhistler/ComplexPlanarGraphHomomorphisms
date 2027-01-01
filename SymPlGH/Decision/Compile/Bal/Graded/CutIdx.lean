module

public import SymPlGH.Decision.Compile.Bal.Graded.GradReadsIn

/-!
# The cuts along a word with listed inner indices

Section 44 (for a path `X : i → j`, `L(X) = D'_i X D_j`, `P(X)` is the product of the
`L`'s on its individual letters, and `J_X : L(X) → P(X)` for all inner insertions ... For each path block of an
original specified map `f̃ = J_Y L(f) J_X^*`) with Section 44 (the new input letters `Z` at `o` are
`L(X) = D'_i X D_j` for a cut letter `X` or a unit path).

The answer tests of a certificate list the blocks at every pair of end indices and every list of inner indices of
the right length, the empty word included at any two end indices. The maps of the cuts with the inner indices listed:

* `PwI`, `JI`, `tildeI`, `cutLsI`: the product word of the cut letters, all inner insertions, the block and the
  cut letters along a word with given end and inner indices (`Cut.Pw`, `Cut.J`, `Cut.tildeL`, `cutLetters`);
* `liftV_PwI`: the product word read on the input letters of the cut letters is the word of their input letters;
* `cutCodesB`, `BrgRd.ol_Lc`: the letter list of the object `L` of a cut letter at the bridge entries;
* `BrgRd.rd_JI`, `BrgRd.rd_tildeLI`, `BrgRd.rd_tildeI`: at bridges read by the bridge entries, the forms of the inner
  insertions and of the blocks read these maps at the listed inner indices.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

namespace GradRd

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded

universe u v

-- The arrows of a category are read through `Category.toCategoryStruct`, as in the files of the forms.
attribute [-instance] CategoryTheory.catToReflQuiver

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κo Λo : Type} {Ro : κo → C} {Do : Λo → C}

/-! ### The cuts with listed inner indices -/

section Defs

variable (br : Bridges d Ro Do)

/-- **The product word of the cut letters along a word with given end and inner indices** (`Cut.Pw`). -/
def PwI : List (Λo ⊕ κo) → br.I → br.I → List br.I → Word (Cut.CL br)
  | [], i, k, _ => .letter (.inr (i, k))
  | [x], i, k, _ => .letter (.inl (x, i, k))
  | x :: x' :: w, i, k, p => match p with
    | [] => .letter (.inl (x, i, k))
    | j :: p => .tensor (.letter (.inl (x, i, j))) (PwI (x' :: w) j k p)

/-- **All inner insertions along a word with given end and inner indices** (`Cut.J`). -/
def JI : (w : List (Λo ⊕ κo)) → (i k : br.I) → (p : List br.I) → Cut.Lo br w i k ⟶ real (Cut.Lc br) (PwI br w i k p)
  | [], _, _, _ => 𝟙 _
  | [_], _, _, _ => 𝟙 _
  | x :: x' :: w, i, k, p => match p with
    | [] => 0
    | j :: p => Cut.ins br [x] (x' :: w) i j k ≫ Cut.Lo br [x] i j ◁ JI (x' :: w) j k p

/-- **The block at given end and inner indices** of a map between the readings of two lists (`Cut.tildeL`). -/
def tildeI {w w' : List (Λo ⊕ κo)} (i k : br.I) (p q : List br.I) (F : Cut.realL Ro Do w ⟶ Cut.realL Ro Do w') :
    real (Cut.Lc br) (PwI br w i k p) ⟶ real (Cut.Lc br) (PwI br w' i k q) :=
  d.adjoint (JI br w i k p) ≫ br.Db' i ◁ (F ▷ br.Db k) ≫ JI br w' i k q

/-- **The cut letters along a word with given end and inner indices**: the letters with their indices, or the empty
path. -/
def cutLsI : List (Λo ⊕ κo) → br.I → br.I → List br.I → List (Cut.CL br)
  | [], i, k, _ => [.inr (i, k)]
  | [x], i, k, _ => [.inl (x, i, k)]
  | x :: x' :: w, i, k, p => match p with
    | [] => [.inl (x, i, k)]
    | j :: p => .inl (x, i, j) :: cutLsI (x' :: w) j k p

/-- The list of cut letters along a word between two inner indices is never empty. -/
theorem cutLsI_ne_nil : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I), cutLsI br w i k p ≠ []
  | [], _, _, _ => List.cons_ne_nil _ _
  | [_], _, _, _ => List.cons_ne_nil _ _
  | _ :: _ :: _, _, _, [] => List.cons_ne_nil _ _
  | _ :: _ :: _, _, _, _ :: _ => List.cons_ne_nil _ _

/-- **The product word read on the input letters of its cut letters** is the word of their input letters. -/
theorem liftV_PwI {κ Λ : Type} {R : κ → C} {D : Λ → C}
    {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc) (ιc : Cut.CL br → gi.ι) :
    ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I),
      liftV gc gi (cutIn gc gi br ιc) (PwI br w i k p) = inWord gc gi ((cutLsI br w i k p).map ιc)
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | _ :: _ :: _, _, _, [] => rfl
  | x :: x' :: w, i, k, j :: p => by
    show Word.tensor (.letter (cutIn gc gi br ιc (.inl (x, i, j))))
      (liftV gc gi (cutIn gc gi br ιc) (PwI br (x' :: w) j k p)) = _
    rw [liftV_PwI gc gi ιc (x' :: w) j k p]
    show _ = inWord gc gi (ιc (.inl (x, i, j)) :: (cutLsI br (x' :: w) j k p).map ιc)
    obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil (cutLsI_ne_nil br (x' :: w) j k p)
    rw [hz]
    rfl

end Defs

/-! ### The letter lists of the cut letters -/

/-- **The letter list of the object `L` of a cut letter** at the bridge entries. -/
def cutCodesB (brg : List BrgC) {br : Bridges d Ro Do} (lc : Λo ⊕ κo → ℕ) (idx : br.I → ℕ) : Cut.CL br → List ℕ
  | .inl (x, i, k) => loC brg [lc x] (idx i) (idx k)
  | .inr (i, k) => loC brg [] (idx i) (idx k)

/-- **Distinct cut letters have distinct letter lists** when the letters and the two ends of the bridges have distinct
codes. -/
theorem cutCodesB_injective (brg : List BrgC) {br : Bridges d Ro Do} {lc : Λo ⊕ κo → ℕ} {idx : br.I → ℕ}
    (hlc : Function.Injective lc) (hD : Function.Injective fun i => dC brg (idx i))
    (hD' : Function.Injective fun i => dPC brg (idx i)) : Function.Injective (cutCodesB brg lc idx) := by
  rintro (⟨x, i, k⟩ | ⟨i, k⟩) (⟨x', i', k'⟩ | ⟨i', k'⟩) h
  · simp only [cutCodesB, loC, rlC, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, -, h3⟩ := h
    rw [hD' h1, hlc h2, hD h3]
  · simp [cutCodesB, loC, rlC] at h
  · simp [cutCodesB, loC, rlC] at h
  · simp only [cutCodesB, loC, rlC, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
    obtain ⟨h1, -, h3⟩ := h
    rw [hD' h1, hD h3]

/-- **The entries along a word with listed inner indices are those of its cut letters.** -/
theorem pathEnts_cutLsI (ans : List AnsC) (brg : List BrgC) {br : Bridges d Ro Do} (lc : Λo ⊕ κo → ℕ)
    (idx : br.I → ℕ) : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I), p.length = w.length - 1 →
    pathEnts ans brg (w.map lc) (idx i) (idx k) (p.map idx) =
      (cutLsI br w i k p).map fun t => cutEnt ans (cutCodesB brg lc idx t)
  | [], _, _, _, _ => rfl
  | [_], _, _, _, _ => rfl
  | _ :: _ :: _, _, _, [], hp => absurd hp (by simp)
  | x :: x' :: w, i, k, j :: p, hp => by
    have ih := pathEnts_cutLsI ans brg lc idx (x' :: w) j k p (by simpa using hp)
    show cutEnt ans (loC brg [lc x] (idx i) (idx j)) ::
      pathEnts ans brg ((x' :: w).map lc) (idx j) (idx k) (p.map idx) = _
    rw [ih]
    rfl

/-- The listed lists of inner indices have the right length and indices below the number of bridges. -/
theorem mem_allPaths {nb : ℕ} : ∀ {n : ℕ} {p : List ℕ}, p ∈ allPaths nb n → p.length = n - 1 ∧ ∀ j ∈ p, j < nb
  | 0, p, h => by
    simp only [allPaths, List.mem_singleton] at h
    subst h
    simp
  | 1, p, h => by
    simp only [allPaths, List.mem_singleton] at h
    subst h
    simp
  | n + 2, p, h => by
    simp only [allPaths, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨j, hj, q, hq, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mem_allPaths hq
    refine ⟨by simp [h1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hj
    · exact h2 x hx

/-- **Every listed list of inner indices numbers indices of the bridges**, of the right length. -/
theorem exists_idxList {br : Bridges d Ro Do} {nb : ℕ} (e : Fin nb ≃ br.I) {n : ℕ} {p : List ℕ}
    (hp : p ∈ allPaths nb n) : ∃ pI : List br.I, pI.length = n - 1 ∧ pI.map (fun i => (e.symm i).val) = p := by
  obtain ⟨h1, h2⟩ := mem_allPaths hp
  refine ⟨p.pmap (fun j hj => e ⟨j, hj⟩) h2, by rw [List.length_pmap, h1], ?_⟩
  rw [List.map_pmap]
  simp only [Equiv.symm_apply_apply]
  exact List.pmap_eq_self.2 fun _ _ => rfl

/-! ### The forms read the cuts -/

namespace BrgRd

variable {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ} {brg : List BrgC}
  {br : Bridges d Ro Do} {lc : Λo ⊕ κo → ℕ} {idx : br.I → ℕ}
  (H : BrgRd r mat rows cols V N brg br lc idx)
include H

local notation "Rd" => Reads r mat rows cols

/-- The realized cut word with listed inner indices is good. -/
theorem good_PwI : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I),
    GoodOb r N (real (Cut.Lc br) (PwI br w i k p))
  | [], i, k, _ => H.good_Lo [] i k
  | [x], i, k, _ => H.good_Lo [x] i k
  | x :: _ :: _, i, k, [] => H.good_Lo [x] i k
  | x :: x' :: w, i, k, j :: p => (H.good_Lo [x] i j).tensor (good_PwI (x' :: w) j k p)

/-- **The form of the inner insertions reads them** at inner indices of the right number (`Cut.J`). -/
theorem rd_JI : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I), p.length = w.length - 1 →
    Rd (JT V brg (w.map lc) (idx i) (idx k) (p.map idx)) (JI br w i k p)
  | [], i, k, _, _ => Reads.tid' H.tab (H.good_Lo [] i k) (H.ol_Lo [] i k)
  | [x], i, k, _, _ => Reads.tid' H.tab (H.good_Lo [x] i k) (H.ol_Lo [x] i k)
  | _ :: _ :: _, _, _, [], hp => absurd hp (by simp)
  | x :: x' :: w, i, k, j :: p, hp => by
    have k1 := H.rd_insT [x] (x' :: w) i j k
    have k2 := Reads.twl' H.tab (H.good_Lo [x] i j) (H.ol_Lo [x] i j) (rd_JI (x' :: w) j k p (by simpa using hp))
      (H.good_PwI (x' :: w) j k p)
    exact Reads.tcomp k1 k2

/-- **The block form reads the block** at inner indices of the right numbers (`Cut.tildeL`). -/
theorem rd_tildeLI {w w' : List (Λo ⊕ κo)} (i k : br.I) {p q : List br.I} (hp : p.length = w.length - 1)
    (hq : q.length = w'.length - 1) {F : Cut.realL Ro Do w ⟶ Cut.realL Ro Do w'} {t : TM} (hF : Rd t F) :
    Rd (tildeLT V brg (w.map lc) (w'.map lc) (idx i) (idx k) (p.map idx) (q.map idx) t) (tildeI br i k p q F) := by
  have k2 := Reads.twl' H.tab (H.good_D' i) (H.D' i)
    (Reads.twr' H.tab hF (H.good_realL w') (H.good_D k) (H.D k)) ((H.good_realL w').tensor (H.good_D k))
  exact Reads.tcomp (Reads.tadj (H.rd_JI w i k p hp)) (Reads.tcomp k2 (H.rd_JI w' i k q hq))

/-- **The block form reads the block of a map between right-nested words** at inner indices of the right numbers
(`Cut.tilde`). -/
theorem rd_tildeI (hlc : ∀ x, lc x ≠ 0) (lx ly : List (Option (Λo ⊕ κo))) (i k : br.I) {p q : List br.I}
    (hp : p.length = (Cut.flatW (rnest lx)).length - 1) (hq : q.length = (Cut.flatW (rnest ly)).length - 1) {f : TM}
    {φ : real (gl Ro Do) (rnest lx) ⟶ real (gl Ro Do) (rnest ly)} (hf : Rd f φ) :
    Rd (tildeT V brg (lx.map (optCode lc)) (ly.map (optCode lc)) (idx i) (idx k) (p.map idx) (q.map idx) f)
      (tildeI br i k p q (Cut.listc (d := d) φ)) := by
  have h := H.rd_tildeLI i k hp hq (H.rd_listcT hlc lx ly hf)
  rw [← fltC_codes hlc lx, ← fltC_codes hlc ly] at h
  exact h

end BrgRd

end GradRd

end SymPlGH.Decision.Compile.Bal.Graded
