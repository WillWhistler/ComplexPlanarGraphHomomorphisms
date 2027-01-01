module

public import SymPlGH.Paper.OddMomentCertificate

/-!
# The encodings of Section 43.2 are isometries

Section 43.2 (remark after Lemma 43.2): "the encodings are isometries, being composed of comparisons
and passages". A map `F` from a string of dimension `n` to one of dimension `m` is an isometry
(`FIso n m F`) if `F^* F = 1`; a map into a sum of standard strings, given by its parts, is an
isometry (`PIso sz n P`) if `Σ_p E_p^* E_p = 1`. The passage of a wire to the front of exchangeable
wires is unitary (`Calc.cfront_iso`), appending a wire is an isometry (`Calc.app_iso`), and so is
every encoding (`Calc.enc_isometry`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile
open scoped BigOperators

/-! ### Flat matrices -/

/-- `F : n → m` is an isometry. -/
def FIso (n m : ℕ) (F : FM) : Prop := fmul n m n (fadj m n F) F = fid n

/-- The Gram matrix `F^* F` of `F : n → m`. -/
def gram (n m : ℕ) (F : FM) : FM := fmul n m n (fadj m n F) F

/-- A map from a string of dimension `n` into a sum of standard strings, given by its parts, is an
isometry. -/
def PIso (sz : Std → ℕ) (n : ℕ) (P : List (Std × FM)) : Prop :=
  (P.map fun e => gram n (sz e.1) e.2).sum = fid n

theorem lsum_flatMap {α β : Type} (P : List α) (g : α → List β) (h : β → FM) :
    ((P.flatMap g).map h).sum = (P.map fun e => ((g e).map h).sum).sum := by
  induction P with
  | nil => simp
  | cons a P ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem fmul_lsum_left {α : Type} (r n c : ℕ) (l : List α) (f : α → FM) (B : FM) :
    fmul r n c (l.map f).sum B = (l.map fun x => fmul r n c (f x) B).sum := by
  induction l with
  | nil => simp [fmul_zero_left]
  | cons a l ih => simp [fmul_add_left, ih]

theorem fmul_lsum_right {α : Type} (r n c : ℕ) (A : FM) (l : List α) (f : α → FM) :
    fmul r n c A (l.map f).sum = (l.map fun x => fmul r n c A (f x)).sum := by
  induction l with
  | nil => simp [fmul_zero_right]
  | cons a l ih => simp [fmul_add_right, ih]

theorem fkron_lsum_left {α : Type} (r₁ c₁ r₂ c₂ : ℕ) (l : List α) (f : α → FM) (B : FM) :
    fkron r₁ c₁ r₂ c₂ (l.map f).sum B = (l.map fun x => fkron r₁ c₁ r₂ c₂ (f x) B).sum := by
  induction l with
  | nil => simp [fkron_zero_left]
  | cons a l ih => simp [fkron_add_left, ih]

theorem fkron_lsum_right {α : Type} (r₁ c₁ r₂ c₂ : ℕ) (A : FM) (l : List α) (f : α → FM) :
    fkron r₁ c₁ r₂ c₂ A (l.map f).sum = (l.map fun x => fkron r₁ c₁ r₂ c₂ A (f x)).sum := by
  induction l with
  | nil => simp [fkron_zero_right]
  | cons a l ih => simp [fkron_add_right, ih]

theorem fadj_lsum {α : Type} (r c : ℕ) (l : List α) (f : α → FM) :
    fadj r c (l.map f).sum = (l.map fun x => fadj r c (f x)).sum := by
  induction l with
  | nil => simp [fadj_zero]
  | cons a l ih => simp [fadj_add, ih]

theorem gram_fmul (n m k : ℕ) (A B : FM) :
    gram n k (fmul k m n A B) = fmul n m n (fadj m n B) (fmul m m n (gram m k A) B) := by
  unfold gram
  rw [fadj_fmul, fmul_assoc n m k n, ← fmul_assoc m k m n]

theorem gram_fkron (n m n' m' : ℕ) (A B : FM) :
    gram (n * n') (m * m') (fkron m n m' n' A B) = fkron n n n' n' (gram n m A) (gram n' m' B) := by
  unfold gram
  rw [fadj_fkron, fmul_fkron]

theorem gram_fid (n : ℕ) : gram n n (fid n) = fid n := by
  unfold gram; rw [fadj_fid, fmul_fid_left (boxed_fid n)]

theorem fiso_fid (n : ℕ) : FIso n n (fid n) := gram_fid n

/-- A composite of isometries is an isometry. -/
theorem fiso_fmul {n m k : ℕ} {F G : FM} (hF : FIso n m F) (hG : FIso m k G) (hb : Boxed m n F) :
    FIso n k (fmul k m n G F) := by
  have h := gram_fmul n m k G F
  unfold FIso at *
  unfold gram at h
  rw [h, hG, fmul_fid_left hb, hF]

/-- A juxtaposition of isometries is an isometry. -/
theorem fiso_fkron {n m n' m' : ℕ} {F G : FM} (hF : FIso n m F) (hG : FIso n' m' G) :
    FIso (n * n') (m * m') (fkron m n m' n' F G) := by
  have h := gram_fkron n m n' m' F G
  unfold FIso at *
  unfold gram at h
  rw [h, hF, hG, fkron_fid]

theorem fiso_congr {n m n' m' : ℕ} {F : FM} (h : FIso n m F) (hn : n = n') (hm : m = m') :
    FIso n' m' F := by
  subst hn hm; exact h

theorem piso_congr {sz : Std → ℕ} {n n' : ℕ} {P : List (Std × FM)} (h : PIso sz n P) (hn : n = n') :
    PIso sz n' P := by
  subst hn; exact h

/-- **An isometry into a sum followed, on each part, by an isometry into a sum.** -/
theorem piso_bind {ι : Type} (sz : Std → ℕ) (n : ℕ) (P : List ι) (szI : ι → ℕ) (E : ι → FM)
    (hP : (P.map fun i => gram n (szI i) (E i)).sum = fid n) (hb : ∀ i ∈ P, Boxed (szI i) n (E i))
    (Q : ι → List (Std × FM)) (hQ : ∀ i ∈ P, PIso sz (szI i) (Q i)) :
    PIso sz n (P.flatMap fun i => (Q i).map fun f => (f.1, fmul (sz f.1) (szI i) n f.2 (E i))) := by
  unfold PIso
  rw [lsum_flatMap, ← hP]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.map_map]
  have e1 : ∀ f : Std × FM, ((fun e : Std × FM => gram n (sz e.1) e.2) ∘
      (fun f : Std × FM => (f.1, fmul (sz f.1) (szI i) n f.2 (E i)))) f =
      fmul n (szI i) n (fadj (szI i) n (E i)) (fmul (szI i) (szI i) n (gram (szI i) (sz f.1) f.2) (E i)) := by
    intro f
    exact gram_fmul n (szI i) (sz f.1) f.2 (E i)
  rw [List.map_congr_left fun f _ => e1 f, ← fmul_lsum_right, ← fmul_lsum_left]
  have hq := hQ i hi
  unfold PIso at hq
  rw [hq, fmul_fid_left (hb i hi)]
  rfl

/-- **An isometry followed by an isometry into a sum.** -/
theorem piso_comp (sz : Std → ℕ) {S M : ℕ} (P : List (Std × FM)) (hP : PIso sz M P) {C : FM}
    (hC : FIso S M C) (hb : Boxed M S C) :
    PIso sz S (P.map fun e => (e.1, fmul (sz e.1) M S e.2 C)) := by
  unfold PIso at *
  rw [List.map_map]
  have e1 : ∀ e : Std × FM, ((fun e : Std × FM => gram S (sz e.1) e.2) ∘
      (fun e : Std × FM => (e.1, fmul (sz e.1) M S e.2 C))) e =
      fmul S M S (fadj M S C) (fmul M M S (gram M (sz e.1) e.2) C) := fun e => gram_fmul S M (sz e.1) e.2 C
  rw [List.map_congr_left fun e _ => e1 e, ← fmul_lsum_right, ← fmul_lsum_left, hP, fmul_fid_left hb]
  exact hC

/-! ### The calculus -/

/-- Proves an equality of dimensions of strings of the calculus. -/
syntax "sz_tac" : tactic
macro_rules
  | `(tactic| sz_tac) => `(tactic| ((simp only [Calc.sz, Calc.ssz, Calc.xsz, Calc.stdL, List.map_cons, List.map_append,
      List.map_nil, List.prod_cons, List.prod_append, List.prod_nil, Nat.mul_one, Nat.one_mul, List.append_nil,
      List.nil_append, List.cons_append, Option.elim]) <;> (try ring)))

namespace Calc

variable (K : Calc)

theorem sz_nil : K.sz [] = 1 := rfl

theorem sz_cons (a : Lt) (w : List Lt) : K.sz (a :: w) = K.ldim a * K.sz w := by
  simp [sz]

theorem sz_append (w w' : List Lt) : K.sz (w ++ w') = K.sz w * K.sz w' := by
  simp [sz, List.prod_append]

theorem sz_single (a : Lt) : K.sz [a] = K.ldim a := by simp [sz]

theorem ssz_split (p : Std) : K.ssz p = K.ssz (p.1, []) * K.xsz p.2 := by
  simp [ssz, stdL, xsz, sz_append]

theorem ssz_none : K.ssz (none, []) = 1 := rfl

theorem ssz_some (l : ℕ) : K.ssz (some l, []) = K.remDim l := by
  simp [ssz, stdL, sz, ldim]

theorem xsz_append (U U' : List Bool) : K.xsz (U ++ U') = K.xsz U * K.xsz U' := by
  simp [xsz, sz_append]

/-- A standard string whose remainder is one of the remainders of the calculus. -/
def VStd (p : Std) : Prop := ∀ l, p.1 = some l → l < K.nRem

/-- A wire of the calculus. -/
def VLt : Lt → Prop
  | .ex _ => True
  | .rem l => l < K.nRem

variable {K}

theorem pas_iso (hX : K.ExRel) (hR : K.RemRel) (u : Bool) {L : Lt} (hL : K.VLt L) :
    FIso (K.sz [.ex u, L]) (K.sz [L, .ex u]) (K.pas u L) := by
  cases L with
  | ex b => exact hX.unitary u b
  | rem l => exact (hR.pass u l hL).1

theorem boxed_cfront (L : Lt) : ∀ U : List Bool,
    Boxed (K.sz (L :: U.map Lt.ex)) (K.sz (U.map Lt.ex ++ [L])) (K.cfront L U)
  | [] => by
    simp only [cfront, one, List.map_nil, List.nil_append]
    exact boxed_fid _
  | u :: U => by
    simp only [cfront, cp, List.map_cons]
    exact (boxed_fmul _ _ _ _ _).mono rfl (by simp)

/-- **The passage of a wire to the front of exchangeable wires is unitary.** -/
theorem cfront_iso (hX : K.ExRel) (hR : K.RemRel) {L : Lt} (hL : K.VLt L) : ∀ U : List Bool,
    FIso (K.sz (U.map Lt.ex ++ [L])) (K.sz (L :: U.map Lt.ex)) (K.cfront L U)
  | [] => by
    simp only [cfront, one, List.map_nil, List.nil_append]
    exact fiso_fid _
  | u :: U => by
    have ih := cfront_iso hX hR hL U
    simp only [cfront, cp, jx, one, List.map_cons]
    refine fiso_fmul (m := K.sz (Lt.ex u :: L :: U.map Lt.ex)) ?_ ?_ ?_
    · exact fiso_congr (fiso_fkron (fiso_fid (K.sz [Lt.ex u])) ih) (by sz_tac) (by sz_tac)
    · exact fiso_congr (fiso_fkron (pas_iso hX hR u hL) (fiso_fid (K.sz (U.map Lt.ex)))) (by sz_tac) (by sz_tac)
    · exact (boxed_fkron _ _ _ _ _ _).mono (by sz_tac) (by sz_tac)

theorem cmpW_iso (hR : K.RemRel) {i : Option ℕ} (hi : K.VStd (i, [])) {L : Lt} (hL : K.VLt L) :
    PIso K.ssz (K.ssz (i, []) * K.ldim L) (K.cmpW i L) := by
  cases L with
  | ex b =>
    have e1 : K.ssz (i, [b]) = K.sz ((i.elim [] fun l => [Lt.rem l]) ++ [Lt.ex b]) := rfl
    have e2 : K.ssz (i, []) * K.ldim (Lt.ex b) = K.sz ((i.elim [] fun l => [Lt.rem l]) ++ [Lt.ex b]) := by
      rw [sz_append, sz_single]; simp [ssz, stdL]
    simp only [cmpW, PIso, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one]
    rw [e1, e2, gram_fid]
  | rem l =>
    cases i with
    | none =>
      simp only [cmpW, PIso, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one]
      rw [show K.ssz (some l, []) = K.sz [Lt.rem l] from rfl,
        show K.ssz (none, []) * K.ldim (Lt.rem l) = K.sz [Lt.rem l] by rw [ssz_none, Nat.one_mul, sz_single],
        gram_fid]
    | some j =>
      have h := hR.cmp j (hi j rfl) l hL
      refine piso_congr (n := K.sz [Lt.rem j, Lt.rem l]) h ?_
      rw [ssz_some]; simp [sz, ldim]

theorem cmpW_vstd (hW : K.WF) {i : Option ℕ} (hi : K.VStd (i, [])) {L : Lt} (hL : K.VLt L) :
    ∀ e ∈ K.cmpW i L, K.VStd e.1 := by
  intro e he
  cases L with
  | ex b =>
    simp only [cmpW, List.mem_singleton] at he
    subst he; exact hi
  | rem l =>
    cases i with
    | none =>
      simp only [cmpW, List.mem_singleton] at he
      subst he; intro l' h; cases h; exact hL
    | some j => exact fun l' h => hW.cmp j (hi j rfl) l hL e he l' h

theorem ssz_app_eq (e : Std) (U : List Bool) : K.ssz (e.1, e.2 ++ U) = K.ssz e * K.xsz U := by
  rw [ssz_split K (e.1, e.2 ++ U)]; dsimp only; rw [ssz_split K e, xsz_append K, Nat.mul_assoc]

/-- **Appending a wire is an isometry.** -/
theorem app_iso (hX : K.ExRel) (hR : K.RemRel) {p : Std} (hp : K.VStd (p.1, [])) {L : Lt} (hL : K.VLt L) :
    PIso K.ssz (K.ssz p * K.ldim L) (K.app p L) := by
  have hQ : PIso K.ssz (K.ssz (p.1, []) * K.ldim L * K.xsz p.2) ((K.cmpW p.1 L).map fun e =>
      ((e.1.1, e.1.2 ++ p.2), fkron (K.ssz e.1) (K.ssz (p.1, []) * K.ldim L) (K.xsz p.2) (K.xsz p.2) e.2
        (fid (K.xsz p.2)))) := by
    unfold PIso
    rw [List.map_map]
    have e1 : ∀ e : Std × FM, ((fun e : Std × FM => gram (K.ssz (p.1, []) * K.ldim L * K.xsz p.2) (K.ssz e.1) e.2) ∘
        fun e : Std × FM => ((e.1.1, e.1.2 ++ p.2), fkron (K.ssz e.1) (K.ssz (p.1, []) * K.ldim L) (K.xsz p.2)
          (K.xsz p.2) e.2 (fid (K.xsz p.2)))) e =
        fkron (K.ssz (p.1, []) * K.ldim L) (K.ssz (p.1, []) * K.ldim L) (K.xsz p.2) (K.xsz p.2)
          (gram (K.ssz (p.1, []) * K.ldim L) (K.ssz e.1) e.2) (fid (K.xsz p.2)) := by
      intro e
      simp only [Function.comp]
      rw [ssz_app_eq e.1 p.2, gram_fkron, gram_fid]
    rw [List.map_congr_left fun e _ => e1 e, ← fkron_lsum_left]
    have h := cmpW_iso hR hp hL
    unfold PIso at h
    rw [h, fkron_fid]
  have hC : FIso (K.ssz p * K.ldim L) (K.ssz (p.1, []) * K.ldim L * K.xsz p.2)
      (fkron (K.ssz (p.1, [])) (K.ssz (p.1, [])) (K.ldim L * K.xsz p.2) (K.xsz p.2 * K.ldim L)
        (fid (K.ssz (p.1, []))) (K.cfront L p.2)) := by
    rw [show K.ldim L * K.xsz p.2 = K.sz (L :: p.2.map Lt.ex) by rw [sz_cons]; rfl,
      show K.xsz p.2 * K.ldim L = K.sz (p.2.map Lt.ex ++ [L]) by rw [sz_append, sz_single]; rfl]
    refine fiso_congr (fiso_fkron (fiso_fid (K.ssz (p.1, []))) (cfront_iso hX hR hL p.2)) ?_ ?_
    · rw [ssz_split K p, sz_append, sz_single, Nat.mul_assoc]; rfl
    · rw [sz_cons, Nat.mul_assoc]; rfl
  have hb : Boxed (K.ssz (p.1, []) * K.ldim L * K.xsz p.2) (K.ssz p * K.ldim L)
      (fkron (K.ssz (p.1, [])) (K.ssz (p.1, [])) (K.ldim L * K.xsz p.2) (K.xsz p.2 * K.ldim L)
        (fid (K.ssz (p.1, []))) (K.cfront L p.2)) :=
    (boxed_fkron _ _ _ _ _ _).mono (by rw [Nat.mul_assoc]) (by rw [ssz_split K p, Nat.mul_assoc])
  have := piso_comp K.ssz _ hQ hC hb
  rw [List.map_map] at this
  exact this

/-- **One step of an encoding is an isometry.** -/
theorem encStep_iso (hX : K.ExRel) (hR : K.RemRel) {src : ℕ} {P : List (Std × FM)} (hP : PIso K.ssz src P)
    (hb : ∀ e ∈ P, Boxed (K.ssz e.1) src e.2) (hv : ∀ e ∈ P, K.VStd e.1) {L : Lt} (hL : K.VLt L) :
    PIso K.ssz (src * K.ldim L) (K.encStep src P L) := by
  refine piso_bind K.ssz (src * K.ldim L) P (fun e => K.ssz e.1 * K.ldim L)
    (fun e => fkron (K.ssz e.1) src (K.ldim L) (K.ldim L) e.2 (fid (K.ldim L))) ?_ ?_ (fun e => K.app e.1 L) ?_
  · unfold PIso at hP
    have e1 : ∀ e : Std × FM, gram (src * K.ldim L) (K.ssz e.1 * K.ldim L)
        (fkron (K.ssz e.1) src (K.ldim L) (K.ldim L) e.2 (fid (K.ldim L))) =
        fkron src src (K.ldim L) (K.ldim L) (gram src (K.ssz e.1) e.2) (fid (K.ldim L)) := by
      intro e; rw [gram_fkron, gram_fid]
    rw [List.map_congr_left fun e _ => e1 e, ← fkron_lsum_left, hP, fkron_fid]
  · intro e _; exact boxed_fkron _ _ _ _ _ _
  · intro e he
    exact app_iso hX hR (fun l h => hv e he l h) hL

theorem encStep_vstd (hW : K.WF) {src : ℕ} {P : List (Std × FM)} (hv : ∀ e ∈ P, K.VStd e.1) {L : Lt}
    (hL : K.VLt L) : ∀ f ∈ K.encStep src P L, K.VStd f.1 := by
  intro f hf
  simp only [encStep, app, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨e, he, _, ⟨g, hg, rfl⟩, rfl⟩ := hf
  exact cmpW_vstd hW (fun l h => hv e he l h) hL g hg

theorem encStep_boxed {src : ℕ} {P : List (Std × FM)} {L : Lt} :
    ∀ f ∈ K.encStep src P L, Boxed (K.ssz f.1) (src * K.ldim L) f.2 := by
  intro f hf
  simp only [encStep, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨e, _, _, _, rfl⟩ := hf
  exact boxed_fmul _ _ _ _ _

theorem sz_take_succ (X : List Lt) {k : ℕ} (hk : k < X.length) :
    K.sz (X.take (k + 1)) = K.sz (X.take k) * K.ldim (X.getD k (Lt.ex false)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, sz_append, sz_single,
    List.getD_eq_getElem _ _ hk]

/-- **The encodings from a remainder are isometries**, at every stage. -/
theorem encFrom_iso_aux (hW : K.WF) (hX : K.ExRel) (hR : K.RemRel) {i : Option ℕ} (hi : K.VStd (i, []))
    (X : List Lt) (hX' : ∀ l, Lt.rem l ∈ X → l < K.nRem) : ∀ k ≤ X.length,
    PIso K.ssz (K.ssz (i, []) * K.sz (X.take k)) ((List.range k).foldl
      (fun parts k => K.encStep (K.ssz (i, []) * K.sz (X.take k)) parts (X.getD k (Lt.ex false)))
      [((i, []), fid (K.ssz (i, [])))]) ∧
    ∀ e ∈ (List.range k).foldl
      (fun parts k => K.encStep (K.ssz (i, []) * K.sz (X.take k)) parts (X.getD k (Lt.ex false)))
      [((i, []), fid (K.ssz (i, [])))], K.VStd e.1 ∧ Boxed (K.ssz e.1) (K.ssz (i, []) * K.sz (X.take k)) e.2
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil, List.take_zero, sz_nil, Nat.mul_one]
    refine ⟨?_, ?_⟩
    · simp only [PIso, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, gram_fid]
    · intro e he
      simp only [List.mem_singleton] at he
      subst he; exact ⟨hi, boxed_fid _⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := encFrom_iso_aux hW hX hR hi X hX' k (Nat.le_of_succ_le hk)
    have hk' : k < X.length := hk
    have hL : K.VLt (X.getD k (Lt.ex false)) := by
      rw [List.getD_eq_getElem _ _ hk']
      generalize hx : X[k] = x
      cases x with
      | ex b => trivial
      | rem l => exact hX' l (hx ▸ List.getElem_mem hk')
    have hsz : K.ssz (i, []) * K.sz (X.take (k + 1)) =
        K.ssz (i, []) * K.sz (X.take k) * K.ldim (X.getD k (Lt.ex false)) := by
      rw [sz_take_succ X hk', Nat.mul_assoc]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hsz]
    refine ⟨encStep_iso hX hR ih1 (fun e he => (ih2 e he).2) (fun e he => (ih2 e he).1) hL, ?_⟩
    intro f hf
    exact ⟨encStep_vstd hW (fun e he => (ih2 e he).1) hL f hf, encStep_boxed f hf⟩

/-- **The encodings are isometries** (Section 43.2, remark after Lemma 43.2): `Σ_p E_p^* E_p = 1` over
the parts of the encoding of a string. -/
theorem enc_isometry (K : Calc) (hW : K.WF) (hR : K.RemRel) (hX : K.ExRel) (X : List Lt)
    (hX' : ∀ l, Lt.rem l ∈ X → l < K.nRem) :
    ((K.enc X).map fun e => fmul (K.sz X) (K.ssz e.1) (K.sz X) (fadj (K.ssz e.1) (K.sz X) e.2) e.2).sum =
      fid (K.sz X) := by
  have h := (encFrom_iso_aux hW hX hR (i := none) (fun l h => by cases h) X hX' X.length le_rfl).1
  rw [List.take_length, ssz_none, Nat.one_mul] at h
  exact h

end Calc

end SymPlGH.Paper.OddMomentCertificate
