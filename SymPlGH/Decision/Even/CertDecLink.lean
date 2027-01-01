module

public import SymPlGH.Decision.Even.CertAug
public import SymPlGH.Decision.Even.CertConcrete

/-!
# The decomposition tokens of an even certificate in its model

See Section 42. In a model of the augmented shape of an even
certificate whose data match the shape, the encodings of a word `R_i R_j` correspond, block by block,
to the token lists `decToks` of the certificate: the name code of a block is the code of its name and
its token list evaluates to its reading (`forall₂_dec`); likewise for the encodings of a letter and
`odecToks` (`forall₂_odec`). Here every block target of the certificate is assumed to be a valid
remainder code.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even

/-- Entrywise related lists with entrywise related images under `f` and `g` have entrywise related
    `flatMap`s. -/
theorem forall₂_flatMap {α β γ δ : Type} {R₀ : α → β → Prop} {R : γ → δ → Prop} {f : α → List γ}
    {g : β → List δ} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R₀ l₁ l₂ →
      (∀ a b, R₀ a b → List.Forall₂ R (f a) (g b)) → List.Forall₂ R (l₁.flatMap f) (l₂.flatMap g)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons hab hl, H => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (H _ _ hab) (forall₂_flatMap hl H)

/-- A pointwise relation between two lists transfers to their images under compatible maps. -/
theorem forall₂_map {α β γ δ : Type} {R₀ : α → β → Prop} {R : γ → δ → Prop} {f : α → γ} {g : β → δ}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R₀ l₁ l₂) (H : ∀ a b, R₀ a b → R (f a) (g b)) :
    List.Forall₂ R (l₁.map f) (l₂.map g) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp H

/-- Entrywise related lists stay related after adding membership in the second list. -/
theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ (fun a b => R a b ∧ b ∈ l₂) l₁ l₂
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hl => .cons ⟨h, List.mem_cons_self⟩
      ((forall₂_mem_right hl).imp fun _ _ hb => ⟨hb.1, List.mem_cons_of_mem _ hb.2⟩)

variable (s : Shape) (lay : EvenLayout) {A : ℕ → FM} (M : Model (evenAug s lay) A)

/-- The size of the name `R_k` in a model of an even certificate is the dimension of its code. -/
theorem osz_rem (hn : s.nsym = 0) (hk : s.kdim = 1) (k : Option (evenAug s lay).Rem) :
    M.r.osz (rem M.R k) = dimC s ((evenAug s lay).ocode k) := by
  rcases k with _ | l
  · simp only [rem, FlatCat.osz, M.r.ol_unit, M.u_eq, szL, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, M.dim_zero, Shape.cdim, ↓reduceIte, evenAug_kdim, hk, dimC, Shape.ocode]
  · show szL M.r.dim (M.r.ol (M.Lt ((evenAug s lay).nsym + l.val + 1))) = _
    rw [M.ol_Lt _ (by omega)]
    simp only [szL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      M.dim_eq _ (Shape.rem_le l)]
    simp [Shape.cdim, dimC, Shape.ocode, hn]

/-- Decoding a remainder code `e ≤ nrem` in the even augmentation and coding again gives `e`. -/
theorem ocode_odec {e : ℕ} (he : e ≤ s.nrem) : (evenAug s lay).ocode ((evenAug s lay).odec e) = e := by
  unfold Shape.odec
  split_ifs with h0 h1
  · subst h0; rfl
  · show e - 1 + 1 = e; omega
  · exfalso; rw [evenAug_nrem] at h1; omega

omit lay in
/-- The dimension of the code `0` is one. -/
theorem dimC_zero : dimC s 0 = 1 := rfl

variable {s lay M}
variable (Dt : M.WData) (hD : Dt.Matches) (hS : M.SlotsRead) (ht : TrivFlat M.r) (hn : s.nsym = 0)
  (hk : s.kdim = 1) (hval : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ s.nrem)

include hD hS ht hn hk hval

/-- The blocks of `e_{i,l}` and the entries of the shape. -/
theorem forall₂_blocks (i : Option (evenAug s lay).Rem) (l : (evenAug s lay).Rem) :
    List.Forall₂ (fun (x : Block M.R M.D (rem M.R i ⊗ M.R l)) (t : ℕ × List MTok) => t.1 = (evenAug s lay).ocode x.1 ∧
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols t.2
        (dimC s t.1, dimC s ((evenAug s lay).ocode i) * dimC s (l.val + 1), M.r.read x.2.2))
      (Dt.E.blocks i l) ((s.eblk ((evenAug s lay).ocode i) l.val).map fun x => (x.1, [(0, x.2.2, 0)])) := by
  have : IsEmpty (evenAug s lay).Sym := by
    unfold Shape.Sym; rw [evenAug_nsym, hn]; infer_instance
  rw [List.forall₂_map_right_iff]
  refine (forall₂_mem_right (hD.blocks i l)).imp fun x e hxe => ?_
  obtain ⟨⟨h1, -, h3⟩, hmem⟩ := hxe
  have hv : e.1 ≤ s.nrem := hval _ _ e hmem
  obtain ⟨hr, hc, -⟩ := hS.block i l e hmem
  refine ⟨by rw [h1, ocode_odec s lay hv], ?_⟩
  refine (ev_slot e.2.2).congr ?_
  rw [hr, hc]
  show (_, _, (evenAug s lay).mat A e.2.2) = _
  rw [← h3]
  congr 1
  · show M.r.osz (normal M.R M.D _ _) = _
    rw [osz_normal' ht, dsz, osz_rem s lay M hn hk, ocode_odec s lay hv]
  congr 1
  show M.r.osz (rem M.R i ⊗ M.R l) = _
  rw [osz_tensor, osz_rem s lay M hn hk]
  congr 1
  exact osz_rem s lay M hn hk (some l)

/-- The size of a remainder position in the model is the code dimension of its code. -/
theorem dsz_eq (k : Option (evenAug s lay).Rem) : dsz M.r M.R k = dimC s ((evenAug s lay).ocode k) :=
  osz_rem s lay M hn hk k

/-- **The decomposition of an old letter and its tokens.** -/
theorem forall₂_odec (o : (evenAug s lay).Rem) :
    List.Forall₂ (fun (b : Block M.R M.D (real (gl M.R M.D) (wordOf (some o)))) (t : ℕ × List MTok) =>
      t.1 = (evenAug s lay).ocode b.1 ∧ Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows
        (evenAug s lay).cols t.2 (dimC s t.1, dimC s (o.val + 1), M.r.read b.2.2))
      (encodings Dt.P Dt.E (wordOf (some o))) (odecToks s o.val) := by
  have : IsEmpty (evenAug s lay).Sym := by
    unfold Shape.Sym; rw [evenAug_nsym, hn]; infer_instance
  refine (List.forall₂_map_left_iff
    (f := fun (b : Block M.R M.D (real (gl M.R M.D) (wordOf (some o)))) => (b.1, M.r.read b.2.2))
    (R := fun (p : Option (evenAug s lay).Rem × FM) (t : ℕ × List MTok) => t.1 = (evenAug s lay).ocode p.1 ∧
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows
      (evenAug s lay).cols t.2 (dimC s t.1, dimC s (o.val + 1), p.2))).mp ?_
  rw [show wordOf (Λ := (evenAug s lay).Sym) (some o) = .letter (.inr o) from rfl,
    read_encodings_letter ht Dt.P Dt.E o, List.forall₂_map_left_iff]
  refine (forall₂_blocks Dt hD hS ht hn hk hval none o).imp fun x t h => ⟨h.1, h.2.congr ?_⟩
  simp [Shape.ocode, dimC_zero]

/-- **The decomposition of a word of two names and its tokens.** -/
theorem forall₂_dec (i j : Option (evenAug s lay).Rem) :
    List.Forall₂ (fun (b : Block M.R M.D (real (gl M.R M.D) (.tensor (wordOf i) (wordOf j)))) (t : ℕ × List MTok) =>
      t.1 = (evenAug s lay).ocode b.1 ∧ Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows
        (evenAug s lay).cols t.2
        (dimC s t.1, dimC s ((evenAug s lay).ocode i) * dimC s ((evenAug s lay).ocode j), M.r.read b.2.2))
      (encodings Dt.P Dt.E (.tensor (wordOf i) (wordOf j)))
      (decToks s ((evenAug s lay).ocode i) ((evenAug s lay).ocode j)) := by
  have : IsEmpty (evenAug s lay).Sym := by
    unfold Shape.Sym; rw [evenAug_nsym, hn]; infer_instance
  refine (List.forall₂_map_left_iff
    (f := fun (b : Block M.R M.D (real (gl M.R M.D) (.tensor (wordOf i) (wordOf j)))) => (b.1, M.r.read b.2.2))
    (R := fun (p : Option (evenAug s lay).Rem × FM) (t : ℕ × List MTok) => t.1 = (evenAug s lay).ocode p.1 ∧
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols t.2
      (dimC s t.1, dimC s ((evenAug s lay).ocode i) * dimC s ((evenAug s lay).ocode j), p.2))).mp ?_
  rw [read_encodings_pair ht Dt.P Dt.E i j]
  rcases i with _ | l <;> rcases j with _ | l'
  · simp only [pairList, decToks, Shape.ocode, ↓reduceIte]
    exact .cons ⟨rfl, (ev_id 1).congr (by simp [dimC_zero, fOps])⟩ .nil
  · simp only [pairList, decToks, Shape.ocode, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel,
      List.forall₂_map_left_iff]
    exact (forall₂_blocks Dt hD hS ht hn hk hval none l')
  · simp only [pairList, decToks, Shape.ocode, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel,
      List.forall₂_map_left_iff]
    refine (forall₂_blocks Dt hD hS ht hn hk hval none l).imp fun x t h => ⟨h.1, h.2.congr ?_⟩
    simp [Shape.ocode, dimC_zero, mul_comm]
  · simp only [pairList, decToks, Shape.ocode, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    refine forall₂_flatMap (List.forall₂_map_right_iff.mp (forall₂_blocks Dt hD hS ht hn hk hval none l))
      fun x x' hx => ?_
    have hy := forall₂_blocks Dt hD hS ht hn hk hval x.1 l'
    rw [← hx.1, List.forall₂_map_right_iff] at hy
    refine forall₂_map hy fun y y' hy' => ⟨hy'.1, ?_⟩
    have e := Ev.mul hy'.2 (Ev.kron hx.2 (ev_id (o := fOps ((evenAug s lay).mat A))
      (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) (dimC s (l'.val + 1)))) (by
        simp only [hx.1])
    refine e.congr ?_
    have h1 : dsz M.r M.R y.1 = dimC s y'.1 := by rw [dsz_eq Dt hD hS ht hn hk hval, ← hy'.1]
    have h2 : dsz M.r M.R x.1 = dimC s x'.1 := by rw [dsz_eq Dt hD hS ht hn hk hval, ← hx.1]
    have h3 : dsz M.r M.R (some l) = dimC s (l.val + 1) := dsz_eq Dt hD hS ht hn hk hval (some l)
    have h4 : dsz M.r M.R (some l') = dimC s (l'.val + 1) := dsz_eq Dt hD hS ht hn hk hval (some l')
    simp only [h1, h2, h3, h4, dimC_zero, one_mul, Shape.ocode, fOps]

end SymPlGH.Decision.Even.Cert
