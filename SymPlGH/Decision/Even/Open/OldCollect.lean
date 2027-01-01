module

public import SymPlGH.Decision.Even.Open.OldNF
public import SymPlGH.Even.Direct.ExprNaturality

/-!
# The collection rule of the old content

Theorem 42.1 and Lemma 14.20: to compose, the outer vacuum list is placed before the inner one. For
a tensor product the second vacuum list is moved to the left of the first through inputs by successive
transports `X M → N X`, inserting the inverse into the owner; the resulting list is sorted by the same transports, and
two consecutive same-shore vacua are replaced by `R^*` on their single product vacuum; every comparison is natural by
the checks of transports, and cups, caps and rotations of owners are natural by the checks of passages (Section 42).
In the expansion (Theorem 42.1), each `Z_i^∨ Z_i` is closed by the nested cap. In each summand the
vacua are collected by
the collection rule, which uses just the tested transports, products and bends; an old disk with several external legs
can be swept starting at any boundary cut, with the bent generators as states and the remaining joins as cups and
caps, so no vacuum moves past a through input.

The calculus is read on assignments. Maps between words are functions of two assignments, composed by summing
over the middle word (`compMap`) and juxtaposed by splitting the assignments (`tensorMap`). The laws used are
those of Theorem 42.1 tests 2 and 4 and the allowedness of the comparisons (`NFLaws`): generated maps are closed
under composition, juxtaposition, adjoints and scalars and contain the identities and the letter cups; the
passages are magic arrays with the mates; two currents of one bank have a product current with
`R^* ω_{12} = ω_1 ⊗ ω_2`, and a current of the bank of `R` passes a current of the bank of `L` by an inverse
transport, `ω_M ⊗ ω_N = β^{-1}(ω_{N'} ⊗ ω_M)`; all these comparisons are generated and natural.

* `NFData.VacRel W X K`: the vacua of the word `W` are `K` applied to the vacua of `X`, with `K` generated and
  natural; closed under composition and juxtaposition (`VacRel.trans`, `VacRel.append`).
* `exists_collect`: every word of bank vacua is `K(ω_B ⊗ ω_A)` with one current of each bank (the collection
  rule).
* `IsNF.juxt`, `IsNF.cap`: the normal form is closed under juxtaposition and under the genuine cap of a word in
  the middle, the two operations of the sweep of Theorem 42.1.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ### Maps on assignments -/

/-- The identity of a word on assignments. -/
abbrev idMap : List ℕ → List ℕ → ℂ := fun o i => if o = i then 1 else 0

/-- The composite `g ∘ f` of two maps on assignments through the middle word `Y`. -/
abbrev compMap (dim : ℕ → ℕ) (Y : Word) (f g : List ℕ → List ℕ → ℂ) : List ℕ → List ℕ → ℂ :=
  fun o i => sumOver dim Y (fun m => g o m * f m i)

/-- The juxtaposition `f ⊗ g` of two maps on assignments, `f : X₁ → Y₁` first. -/
abbrev tensorMap (X₁ Y₁ : Word) (f g : List ℕ → List ℕ → ℂ) : List ℕ → List ℕ → ℂ :=
  fun o i => f (o.take Y₁.length) (i.take X₁.length) * g (o.drop Y₁.length) (i.drop X₁.length)

/-- The adjoint of a map on assignments. -/
abbrev adjMap (f : List ℕ → List ℕ → ℂ) : List ℕ → List ℕ → ℂ := fun x y => star (f y x)

/-- The genuine cap of a word `Z` on `Z^∨ Z`, a map to the empty word. -/
abbrev capMap (Z : Word) : List ℕ → List ℕ → ℂ :=
  fun o i => if o = [] ∧ i.drop Z.length = (i.take Z.length).reverse then 1 else 0

/-! ### Assignments -/

section Assign

variable {dim : ℕ → ℕ}

/-- A valid assignment of a word has one entry per letter. -/
theorem nfValid_length {W : Word} {l : List ℕ} (h : Valid dim W l) : l.length = W.length :=
  (List.Forall₂.length_eq h).symm

/-- Valid assignments of two words concatenate to a valid assignment of the concatenated word. -/
theorem nfValid_append {U V : Word} {u v : List ℕ} (hu : Valid dim U u) (hv : Valid dim V v) :
    Valid dim (U ++ V) (u ++ v) :=
  List.rel_append hu hv

/-- Taking the first `|U|` entries of `u ++ v`, with `u` valid for `U`, gives `u`. -/
theorem nfTake_append {U : Word} {u v : List ℕ} (hu : Valid dim U u) : (u ++ v).take U.length = u := by
  rw [← nfValid_length hu]; simp

/-- Dropping the first `|U|` entries of `u ++ v`, with `u` valid for `U`, gives `v`. -/
theorem nfDrop_append {U : Word} {u v : List ℕ} (hu : Valid dim U u) : (u ++ v).drop U.length = v := by
  rw [← nfValid_length hu]; simp

/-- A word with a letter of dimension zero has no assignment. -/
theorem nfNotValid_of_mem {W : Word} {a : Letter} (ha : a ∈ W) (h0 : dim a.1 = 0) (l : List ℕ) : ¬ Valid dim W l := by
  intro hl
  induction hl with
  | nil => exact absurd ha List.not_mem_nil
  | @cons b i W' l' hi _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · omega
    · exact ih ha'

/-- A sum over a word without assignments vanishes. -/
theorem nfSumOver_eq_zero {W : Word} (hno : ∀ l, ¬ Valid dim W l) (f : List ℕ → ℂ) :
    sumOver dim W f = 0 := by
  induction W generalizing f with
  | nil => exact absurd List.Forall₂.nil (hno [])
  | cons a W ih =>
    simp only [sumOver]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hW : ∀ l, ¬ Valid dim W l
    · exact ih hW _
    · push Not at hW
      obtain ⟨l, hl⟩ := hW
      exact (hno (i.val :: l) (List.Forall₂.cons i.isLt hl)).elim

end Assign

/-! ### Naturality -/

section Natural

variable {dim : ℕ → ℕ} {n : ℕ} {h : Blocks ℂ}

/-- A map out of or into a word without assignments is natural. -/
theorem nfNatural_of_noValid {X Y : Word} {f : List ℕ → List ℕ → ℂ}
    (hno : (∀ x, ¬ Valid dim X x) ∨ (∀ y, ¬ Valid dim Y y)) : IsNaturalMap dim n h X Y f := by
  intro i j _ _ y' x vy vx
  rcases hno with h' | h'
  · exact absurd vx (h' x)
  · exact absurd vy (h' y')

end Natural

/-! ### Relations between vacua -/

namespace NFData

variable (d : NFData)

/-- **The vacua of `W` are `K` applied to the vacua of `X`**, with `K : X → W` generated and natural for the
passages of both strands. -/
def VacRel (W X : Word) (K : List ℕ → List ℕ → ℂ) : Prop :=
  d.GenMap X W K ∧ (∀ sh, IsNaturalMap d.dim d.q (d.pass sh) X W K) ∧
    ∀ w, Valid d.dim W w → vacProd d.vac W w = sumOver d.dim X (fun x => K w x * vacProd d.vac X x)

end NFData

/-- **The laws of the old calculus** (Theorem 42.1: the checks of passages and of old operations, Section 42), read on
assignments: the letters
off the list `letters` have dimension zero; the passages of both strands are magic arrays on the letters with the
mates; generated maps are closed under the operations of the plane calculus and contain the identities and the
coordinate cups of the letters; two currents of one bank have a product current, `ω_M ⊗ ω_N = R^* ω_P`; a current
`N` of the bank of `R` passes a current `M` of the bank of `L` by an inverse transport,
`ω_M ⊗ ω_N = β^{-1}(ω_{N'} ⊗ ω_M)`. -/
structure NFLaws (d : NFData) (letters : List ℕ) : Prop where
  dim_off : ∀ x, x ∉ letters → d.dim x = 0
  magic : ∀ sh, MagicBlocks d.dim letters d.q (d.pass sh)
  mate : ∀ sh, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, d.pass sh (x.1, !x.2) j i a b = d.pass sh x i j b a
  gen_congr : ∀ {X Y : Word} {J J' : List ℕ → List ℕ → ℂ}, d.GenMap X Y J →
    (∀ y x, Valid d.dim Y y → Valid d.dim X x → J y x = J' y x) → d.GenMap X Y J'
  gen_id : ∀ W : Word, d.GenMap W W idMap
  gen_comp : ∀ {X Y Z : Word} {f g : List ℕ → List ℕ → ℂ}, d.GenMap X Y f → d.GenMap Y Z g →
    d.GenMap X Z (compMap d.dim Y f g)
  gen_tensor : ∀ {X₁ Y₁ X₂ Y₂ : Word} {f g : List ℕ → List ℕ → ℂ}, d.GenMap X₁ Y₁ f → d.GenMap X₂ Y₂ g →
    d.GenMap (X₁ ++ X₂) (Y₁ ++ Y₂) (tensorMap X₁ Y₁ f g)
  gen_adj : ∀ {X Y : Word} {f : List ℕ → List ℕ → ℂ}, d.GenMap X Y f → d.GenMap Y X (adjMap f)
  gen_smul : ∀ {X Y : Word} {f : List ℕ → List ℕ → ℂ} (c : ℂ), d.GenMap X Y f → d.GenMap X Y fun y x => c * f y x
  gen_cup : ∀ a : Letter, ∃ J : List ℕ → List ℕ → ℂ, d.GenMap [] [a, (a.1, !a.2)] J ∧
    ∀ x y, x < d.dim a.1 → y < d.dim a.1 → J [x, y] [] = if y = x then 1 else 0
  prod : ∀ (sh : Bool) (M N : Letter), d.bank sh M → d.bank sh N →
    ∃ P, d.bank sh P ∧ ∃ Rs, d.VacRel [M, N] [P] Rs
  trans : ∀ M N : Letter, d.bank false M → d.bank true N →
    ∃ N', d.bank true N' ∧ ∃ Bi, d.VacRel [M, N] [N', M] Bi

namespace NFLaws

variable {d : NFData} {letters : List ℕ} (L : NFLaws d letters)
include L

omit L in
/-- Generated kernels are invariant under rewriting the words by equalities. -/
theorem gen_cast {X Y X' Y' : Word} {J : List ℕ → List ℕ → ℂ} (h : d.GenMap X Y J) (hX : X = X') (hY : Y = Y') :
    d.GenMap X' Y' J := by
  subst hX hY; exact h

/-! ### The vacuum relations -/

omit L in
/-- The vacuum product of a concatenated word and assignment is the product of the vacuum products. -/
theorem vacProd_append (vac : Letter → ℕ → ℂ) {W₁ : Word} {w₁ : List ℕ} (hw : w₁.length = W₁.length)
    (W₂ : Word) (w₂ : List ℕ) : vacProd vac (W₁ ++ W₂) (w₁ ++ w₂) = vacProd vac W₁ w₁ * vacProd vac W₂ w₂ := by
  induction W₁ generalizing w₁ with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at hw
    subst hw; simp [vacProd]
  | cons M W ih =>
    cases w₁ with
    | nil => simp at hw
    | cons a w =>
      simp only [List.cons_append, vacProd]
      rw [ih (by simpa using hw)]
      ring

/-- Every word is vacuum related to itself by the identity. -/
theorem vacRel_refl (W : Word) : d.VacRel W W idMap := by
  refine ⟨L.gen_id W, fun sh => isNaturalMap_identity W, fun w hw => ?_⟩
  exact (MagicBlocks.sumOver_delta d.dim W w hw (vacProd d.vac W)).symm

/-- Vacuum relations compose. -/
theorem vacRel_trans {W X Z : Word} {K₁ K₂ : List ℕ → List ℕ → ℂ} (h₁ : d.VacRel W X K₁)
    (h₂ : d.VacRel X Z K₂) : d.VacRel W Z (compMap d.dim X K₂ K₁) := by
  refine ⟨L.gen_comp h₂.1 h₁.1, fun sh => isNaturalMap_comp (h₂.2.1 sh) (h₁.2.1 sh), fun w hw => ?_⟩
  rw [h₁.2.2 w hw]
  calc sumOver d.dim X (fun x => K₁ w x * vacProd d.vac X x)
      = sumOver d.dim X (fun x => sumOver d.dim Z (fun z => K₁ w x * (K₂ x z * vacProd d.vac Z z))) := by
        refine sumOver_congr d.dim X fun x hx => ?_
        rw [h₂.2.2 x hx, sumOver_mul_left]
    _ = sumOver d.dim Z (fun z => sumOver d.dim X (fun x => K₁ w x * (K₂ x z * vacProd d.vac Z z))) :=
        sumOver_comm (dim := d.dim) X Z _
    _ = sumOver d.dim Z (fun z => compMap d.dim X K₂ K₁ w z * vacProd d.vac Z z) := by
        refine sumOver_congr d.dim Z fun z _ => ?_
        simp only [compMap]
        rw [mul_comm, ← sumOver_mul_left]
        exact sumOver_congr d.dim X fun x _ => by ring

/-- Vacuum relations are closed under tensor products. -/
theorem vacRel_append {W₁ X₁ W₂ X₂ : Word} {K₁ K₂ : List ℕ → List ℕ → ℂ} (h₁ : d.VacRel W₁ X₁ K₁)
    (h₂ : d.VacRel W₂ X₂ K₂) : d.VacRel (W₁ ++ W₂) (X₁ ++ X₂) (tensorMap X₁ W₁ K₁ K₂) := by
  refine ⟨L.gen_tensor h₁.1 h₂.1, fun sh => isNaturalMap_tensor (h₁.2.1 sh) (h₂.2.1 sh), fun w hw => ?_⟩
  have v1 := Valid.take_append hw
  have v2 := Valid.drop_append hw
  have ew : w = w.take W₁.length ++ w.drop W₁.length := (List.take_append_drop _ _).symm
  rw [ew, vacProd_append d.vac (nfValid_length v1), h₁.2.2 _ v1, h₂.2.2 _ v2, sumOver_append_word]
  rw [← sumOver_mul_right_word]
  refine sumOver_congr d.dim X₁ fun x₁ hx₁ => ?_
  rw [← sumOver_mul_left]
  refine sumOver_congr d.dim X₂ fun x₂ hx₂ => ?_
  simp only [tensorMap, nfTake_append hx₁, nfDrop_append hx₁, nfTake_append v1,
    nfDrop_append v1]
  rw [vacProd_append d.vac (nfValid_length hx₁)]
  ring


/-- **The unit state has the normal form**: one term with no vacuum and the identity of the empty word. -/
theorem isNF_one : d.IsNF [] fun _ => 1 := by
  refine ⟨[⟨none, none, idMap⟩], fun y hy => ?_, fun τ hτ => ?_⟩
  · cases hy
    simp [NFTerm.state, NFTerm.word, sumOver, vacProd]
  · rw [List.mem_singleton] at hτ
    subst hτ
    exact ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp), L.gen_id [],
      fun sh => isNaturalMap_identity []⟩

/-! ### The collection rule -/

omit L in
/-- The only member of `some M` is `M`. -/
theorem nfMem_some {M N : Letter} (h : N ∈ some M) : N = M := by
  rw [Option.mem_def, Option.some_inj] at h; exact h.symm

/-- One step of the collection rule: a vacuum in front of a collected pair `ω_{B'} ⊗ ω_{A'}`. -/
theorem collect_cons (M : Letter) (hM : d.bank true M ∨ d.bank false M) (B' A' : Option Letter)
    (hB' : ∀ N ∈ B', d.bank true N) (hA' : ∀ N ∈ A', d.bank false N) :
    ∃ B A : Option Letter, (∀ N ∈ B, d.bank true N) ∧ (∀ N ∈ A, d.bank false N) ∧
      ∃ K, d.VacRel (M :: (B'.toList ++ A'.toList)) (B.toList ++ A.toList) K := by
  rcases hM with hM | hM
  · cases B' with
    | none =>
      exact ⟨some M, A', fun N hN => by rw [nfMem_some hN]; exact hM, hA', idMap, L.vacRel_refl _⟩
    | some N =>
      obtain ⟨P, hP, Rs, hRs⟩ := L.prod true M N hM (hB' N rfl)
      exact ⟨some P, A', fun N' hN' => by rw [nfMem_some hN']; exact hP, hA', _,
        L.vacRel_append hRs (L.vacRel_refl A'.toList)⟩
  · cases B' with
    | none =>
      cases A' with
      | none => exact ⟨none, some M, fun _ h => absurd h (by simp), fun N hN => by rw [nfMem_some hN]; exact hM,
          idMap, L.vacRel_refl _⟩
      | some N =>
        obtain ⟨P, hP, Rs, hRs⟩ := L.prod false M N hM (hA' N rfl)
        exact ⟨none, some P, fun _ h => absurd h (by simp), fun N' hN' => by rw [nfMem_some hN']; exact hP, Rs, hRs⟩
    | some N =>
      obtain ⟨N', hN', Bi, hBi⟩ := L.trans M N hM (hB' N rfl)
      cases A' with
      | none =>
        exact ⟨some N', some M, fun N₁ h => by rw [nfMem_some h]; exact hN',
          fun N₁ h => by rw [nfMem_some h]; exact hM, Bi, hBi⟩
      | some N₂ =>
        obtain ⟨P, hP, Rs, hRs⟩ := L.prod false M N₂ hM (hA' N₂ rfl)
        have h1 := L.vacRel_append hBi (L.vacRel_refl [N₂])
        have h2 := L.vacRel_append (L.vacRel_refl [N']) hRs
        exact ⟨some N', some P, fun N₁ h => by rw [nfMem_some h]; exact hN',
          fun N₁ h => by rw [nfMem_some h]; exact hP, _, L.vacRel_trans h1 h2⟩

/-- **The collection rule** (for Theorem 42.1): every word of vacua of currents of the two banks is `K(ω_B ⊗ ω_A)` for
one current `B` of the bank of `R` and one current `A` of the bank of `L` (or none), with `K` generated and natural
for both strands. -/
theorem exists_collect : ∀ W : Word, (∀ M ∈ W, d.bank true M ∨ d.bank false M) →
    ∃ B A : Option Letter, (∀ N ∈ B, d.bank true N) ∧ (∀ N ∈ A, d.bank false N) ∧
      ∃ K, d.VacRel W (B.toList ++ A.toList) K
  | [], _ => ⟨none, none, fun _ h => absurd h (by simp), fun _ h => absurd h (by simp), idMap, L.vacRel_refl []⟩
  | M :: W, hW => by
    obtain ⟨B', A', hB', hA', K', hK'⟩ := exists_collect W fun N hN => hW N (List.mem_cons_of_mem M hN)
    obtain ⟨B, A, hB, hA, K₂, hK₂⟩ := L.collect_cons M (hW M List.mem_cons_self) B' A' hB' hA'
    exact ⟨B, A, hB, hA, _, L.vacRel_trans (L.vacRel_append (L.vacRel_refl [M]) hK') hK₂⟩

/-! ### Juxtaposition -/

omit L in
/-- A sum of a product over an appended word splits into the product of the sums. -/
theorem nfSumOver_append_mul (dim : ℕ → ℕ) (U V : Word) (F G : List ℕ → ℂ) :
    sumOver dim (U ++ V) (fun m => F (m.take U.length) * G (m.drop U.length)) = sumOver dim U F * sumOver dim V G := by
  rw [sumOver_append_word, ← sumOver_mul_right_word]
  refine sumOver_congr dim U fun x hx => ?_
  rw [← sumOver_mul_left]
  exact sumOver_congr dim V fun x' _ => by rw [nfTake_append hx, nfDrop_append hx]

/-- **The juxtaposition of two terms has the normal form**: the vacua of the two terms are collected. -/
theorem term_juxt {u v : Word} {τ₁ τ₂ : NFTerm} (h₁ : d.Term u τ₁) (h₂ : d.Term v τ₂) :
    d.IsNF (u ++ v) fun l => τ₁.state d.dim d.vac (l.take u.length) * τ₂.state d.dim d.vac (l.drop u.length) := by
  obtain ⟨hB₁, hA₁, hG₁, hN₁⟩ := h₁
  obtain ⟨hB₂, hA₂, hG₂, hN₂⟩ := h₂
  have hW : ∀ M ∈ τ₁.word ++ τ₂.word, d.bank true M ∨ d.bank false M := by
    intro M hM
    simp only [NFTerm.word, List.mem_append, Option.mem_toList] at hM
    rcases hM with (h | h) | (h | h)
    · exact Or.inl (hB₁ M h)
    · exact Or.inr (hA₁ M h)
    · exact Or.inl (hB₂ M h)
    · exact Or.inr (hA₂ M h)
  obtain ⟨B, A, hB, hA, K, hK⟩ := L.exists_collect _ hW
  refine ⟨[⟨B, A, compMap d.dim (τ₁.word ++ τ₂.word) K (tensorMap τ₁.word u τ₁.J τ₂.J)⟩], fun l hl => ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, NFTerm.state, NFTerm.word]
    set T := tensorMap τ₁.word u τ₁.J τ₂.J
    set W := τ₁.word ++ τ₂.word
    calc τ₁.state d.dim d.vac (l.take u.length) * τ₂.state d.dim d.vac (l.drop u.length)
        = sumOver d.dim W (fun m => T l m * vacProd d.vac W m) := by
          simp only [NFTerm.state, W, T, tensorMap]
          rw [← nfSumOver_append_mul]
          refine sumOver_congr d.dim _ fun m hm => ?_
          have v1 := Valid.take_append hm
          rw [show m = m.take τ₁.word.length ++ m.drop τ₁.word.length from (List.take_append_drop _ _).symm,
            vacProd_append d.vac (nfValid_length v1), nfTake_append v1, nfDrop_append v1]
          ring
      _ = sumOver d.dim W (fun m => T l m * sumOver d.dim (B.toList ++ A.toList)
            (fun ba => K m ba * vacProd d.vac (B.toList ++ A.toList) ba)) :=
          sumOver_congr d.dim W fun m hm => by rw [hK.2.2 m hm]
      _ = sumOver d.dim (B.toList ++ A.toList) (fun ba => sumOver d.dim W (fun m => T l m * K m ba) *
            vacProd d.vac (B.toList ++ A.toList) ba) := by
          refine Eq.trans (sumOver_congr d.dim W fun m _ => (sumOver_mul_left d.dim _ _ _).symm) ?_
          rw [sumOver_comm (dim := d.dim)]
          refine sumOver_congr d.dim _ fun ba _ => ?_
          rw [← sumOver_mul_right_word]
          exact sumOver_congr d.dim W fun m _ => by ring
  · intro σ hσ
    rw [List.mem_singleton] at hσ
    subst hσ
    exact ⟨hB, hA, L.gen_comp hK.1 (L.gen_tensor hG₁ hG₂),
      fun sh => isNaturalMap_comp (hK.2.1 sh) (isNaturalMap_tensor (hN₁ sh) (hN₂ sh))⟩

/-- **The normal form is closed under juxtaposition.** -/
theorem isNF_juxt {u v : Word} {t s : List ℕ → ℂ} (ht : d.IsNF u t) (hs : d.IsNF v s) :
    d.IsNF (u ++ v) fun l => t (l.take u.length) * s (l.drop u.length) := by
  obtain ⟨T, eT, gT⟩ := ht
  obtain ⟨S, eS, gS⟩ := hs
  have key := NFData.IsNF.listSum T (fun τ₁ l => (S.map fun τ₂ =>
      τ₁.state d.dim d.vac (l.take u.length) * τ₂.state d.dim d.vac (l.drop u.length)).sum)
    (fun τ₁ h₁ => NFData.IsNF.listSum S _ fun τ₂ h₂ => L.term_juxt (gT τ₁ h₁) (gS τ₂ h₂))
  refine key.congr fun l hl => ?_
  rw [eT _ (Valid.take_append hl), eS _ (Valid.drop_append hl), ← List.sum_map_mul_right]
  congr 1
  exact List.map_congr_left fun τ₁ _ => List.sum_map_mul_left _ _ _

end NFLaws

/-! ### The cap of a word in the middle -/

/-- The state on `u v` obtained from a state on `u Z^∨ Z v` by the genuine cap of `Z`. -/
def capState (dim : ℕ → ℕ) (u Z : Word) (t : List ℕ → ℂ) : List ℕ → ℂ :=
  fun l => sumOver dim Z (fun z => t (l.take u.length ++ (z.reverse ++ z ++ l.drop u.length)))

/-- The map `1_u ⊗ cap_Z ⊗ 1_v : u Z^∨ Z v → u v`. -/
abbrev capOp (u Z : Word) : List ℕ → List ℕ → ℂ :=
  tensorMap u u idMap (tensorMap (WordNode.dualWord Z ++ Z) [] (capMap Z) idMap)

/-- The dual word has the length of the word. -/
theorem nfLength_dualWord (Z : Word) : (WordNode.dualWord Z).length = Z.length := by
  simp [WordNode.dualWord]

/-- The cap map with empty inner word is the indicator that the second index is the reverse of the
    first. -/
theorem nfCapMap_nil_append {Z : Word} {a z : List ℕ} (ha : a.length = Z.length) :
    capMap Z [] (a ++ z) = if z = a.reverse then 1 else 0 := by
  simp only [capMap, true_and]
  rw [← ha, List.drop_left, List.take_left]

/-- A sum over a word commutes with a list sum. -/
theorem nfSumOver_listSum {ι : Type*} (dim : ℕ → ℕ) (W : Word) (l : List ι) (f : ι → List ℕ → ℂ) :
    sumOver dim W (fun x => (l.map fun i => f i x).sum) = (l.map fun i => sumOver dim W (f i)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction W with
    | nil => rfl
    | cons a W ih => simp only [sumOver, ih, Finset.sum_const_zero]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sumOver_add, ih]

/-- **The cap contracts**: summing against `1_u ⊗ cap_Z ⊗ 1_v` puts `z^∨ z` in the middle. -/
theorem sumOver_capOp (dim : ℕ → ℕ) {u Z v : Word} {l : List ℕ} (hl : Valid dim (u ++ v) l) (F : List ℕ → ℂ) :
    sumOver dim (u ++ (WordNode.dualWord Z ++ Z ++ v)) (fun m => capOp u Z l m * F m) = capState dim u Z F l := by
  have v1 := Valid.take_append hl
  have v3 := Valid.drop_append hl
  rw [sumOver_append_word]
  have step1 : ∀ m₁, Valid dim u m₁ →
      sumOver dim (WordNode.dualWord Z ++ Z ++ v) (fun r => capOp u Z l (m₁ ++ r) * F (m₁ ++ r)) =
        (if l.take u.length = m₁ then 1 else 0) * sumOver dim (WordNode.dualWord Z ++ Z ++ v)
          (fun r => capMap Z [] (r.take (WordNode.dualWord Z ++ Z).length) *
            (if l.drop u.length = r.drop (WordNode.dualWord Z ++ Z).length then 1 else 0) * F (m₁ ++ r)) := by
    intro m₁ hm₁
    rw [← sumOver_mul_left]
    refine sumOver_congr dim _ fun r _ => ?_
    simp only [capOp, tensorMap, nfTake_append hm₁, nfDrop_append hm₁, List.length_nil, List.take_zero,
      List.drop_zero]
    ring
  rw [sumOver_congr dim u step1, MagicBlocks.sumOver_delta dim u _ v1, sumOver_append_word]
  have step2 : ∀ r₂, Valid dim (WordNode.dualWord Z ++ Z) r₂ →
      sumOver dim v (fun m₃ => capMap Z [] ((r₂ ++ m₃).take (WordNode.dualWord Z ++ Z).length) *
        (if l.drop u.length = (r₂ ++ m₃).drop (WordNode.dualWord Z ++ Z).length then 1 else 0) *
          F (l.take u.length ++ (r₂ ++ m₃))) =
        capMap Z [] r₂ * F (l.take u.length ++ (r₂ ++ l.drop u.length)) := by
    intro r₂ hr₂
    simp only [nfTake_append hr₂, nfDrop_append hr₂]
    rw [← MagicBlocks.sumOver_delta dim v _ v3 (fun m₃ => capMap Z [] r₂ * F (l.take u.length ++ (r₂ ++ m₃)))]
    exact sumOver_congr dim v fun m₃ _ => by ring
  rw [sumOver_congr dim _ step2, sumOver_append_word]
  have step3 : ∀ a, Valid dim (WordNode.dualWord Z) a →
      sumOver dim Z (fun z => capMap Z [] (a ++ z) * F (l.take u.length ++ (a ++ z ++ l.drop u.length))) =
        sumOver dim Z (fun z => (if a = z.reverse then 1 else 0) *
          F (l.take u.length ++ (z.reverse ++ z ++ l.drop u.length))) := by
    intro a ha
    have la : a.length = Z.length := by rw [nfValid_length ha, nfLength_dualWord]
    refine sumOver_congr dim Z fun z _ => ?_
    rw [nfCapMap_nil_append la]
    by_cases e : a = z.reverse
    · subst e; simp
    · have e' : ¬ z = a.reverse := fun h' => e (by rw [h', List.reverse_reverse])
      simp [e, e']
  rw [sumOver_congr dim _ step3, sumOver_comm (dim := dim)]
  refine sumOver_congr dim Z fun z hz => ?_
  refine Eq.trans (sumOver_congr dim _ fun a _ => ?_) (MagicBlocks.sumOver_delta dim (WordNode.dualWord Z) z.reverse
    (valid_dualWord_reverse hz) (fun _ => F (l.take u.length ++ (z.reverse ++ z ++ l.drop u.length))))
  by_cases e : a = z.reverse
  · simp [e]
  · simp [e, Ne.symm e]

namespace NFLaws

variable {d : NFData} {letters : List ℕ} (L : NFLaws d letters)
include L

/-- **The genuine cap is natural** for both strands (Theorem 42.1 test 2, the mates). -/
theorem capMap_natural (Z : Word) (sh : Bool) :
    IsNaturalMap d.dim d.q (d.pass sh) (WordNode.dualWord Z ++ Z) [] (capMap Z) := by
  by_cases hZ : ∀ a ∈ Z, a.1 ∈ letters
  · refine (L.magic sh).cap_natural Z (fun a ha => ?_) (fun x hx j i a b => ?_)
    · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
      obtain ⟨⟨b, fb⟩, hb, rfl⟩ := ha
      exact hZ (b, fb) hb
    · refine L.mate sh x ?_ j i a b
      rcases List.mem_append.1 hx with hx | hx
      · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
        obtain ⟨⟨b', fb⟩, hb, rfl⟩ := hx
        exact hZ (b', fb) hb
      · exact hZ x hx
  · push Not at hZ
    obtain ⟨a, ha, hna⟩ := hZ
    exact nfNatural_of_noValid (Or.inl fun x hx =>
      nfNotValid_of_mem (List.mem_append_right _ ha) (L.dim_off _ hna) x hx)

/-- **The genuine cap of every word is generated**, from the coordinate cups of its letters. -/
theorem gen_capMap : ∀ Z : Word, d.GenMap (WordNode.dualWord Z ++ Z) [] (capMap Z)
  | [] => by
    refine gen_cast (L.gen_congr (L.gen_id []) fun y x hy hx => ?_) rfl rfl
    have h1 : y = [] := by cases hy; rfl
    have h2 : x = [] := by cases hx; rfl
    subst h1 h2
    simp [idMap, capMap]
  | a :: Z => by
    obtain ⟨J, hJ, vJ⟩ := L.gen_cup (a.1, !a.2)
    have hcap : d.GenMap [(a.1, !a.2), a] [] (adjMap J) := gen_cast (L.gen_adj hJ) (by simp) rfl
    have hD := L.gen_tensor (L.gen_id (WordNode.dualWord Z)) (L.gen_tensor hcap (L.gen_id Z))
    have hD' := gen_cast hD rfl (show WordNode.dualWord Z ++ ([] ++ Z) = WordNode.dualWord Z ++ Z by simp)
    have hC := L.gen_comp hD' (gen_capMap Z)
    refine gen_cast (L.gen_congr hC fun y x hy hx => ?_) (by simp [WordNode.dualWord]) rfl
    cases hy
    obtain ⟨x₁, x', rfl, hx1, hx'⟩ : ∃ x₁ x', x = x₁ ++ x' ∧ Valid d.dim (WordNode.dualWord Z) x₁ ∧
        Valid d.dim ([(a.1, !a.2), a] ++ Z) x' :=
      ⟨_, _, (List.take_append_drop _ _).symm, Valid.take_append hx, Valid.drop_append hx⟩
    obtain ⟨p, r', x₂, rfl, hp1, hp2, hx3⟩ : ∃ p r' x₂, x' = p :: r' :: x₂ ∧ p < d.dim a.1 ∧ r' < d.dim a.1 ∧
        Valid d.dim Z x₂ := by
      rcases hx' with _ | ⟨hp1, _ | ⟨hp2, hx3⟩⟩
      exact ⟨_, _, _, rfl, hp1, hp2, hx3⟩
    have lx1 : x₁.length = Z.length := by rw [nfValid_length hx1, nfLength_dualWord]
    have vJ' : J [p, r'] [] = if r' = p then 1 else 0 := vJ p r' hp1 hp2
    have hval : ∀ m₁ m₂, Valid d.dim (WordNode.dualWord Z) m₁ →
        capMap Z [] (m₁ ++ m₂) * tensorMap (WordNode.dualWord Z) (WordNode.dualWord Z) idMap
          (tensorMap [(a.1, !a.2), a] [] (adjMap J) idMap) (m₁ ++ m₂) (x₁ ++ p :: r' :: x₂) =
        (capMap Z [] (m₁ ++ m₂) * (if r' = p then 1 else 0) * (if m₂ = x₂ then 1 else 0)) *
          (if m₁ = x₁ then 1 else 0) := by
      intro m₁ m₂ hm₁
      simp only [tensorMap, adjMap, idMap, nfTake_append hm₁, nfDrop_append hm₁, nfTake_append hx1,
        nfDrop_append hx1, List.length_nil, List.take_zero, List.drop_zero, List.length_cons]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, vJ']
      by_cases e1 : m₁ = x₁ <;> by_cases e2 : m₂ = x₂ <;> by_cases e3 : r' = p <;>
        simp [e1, e2, e3]
    simp only [compMap]
    rw [sumOver_append_word]
    rw [sumOver_congr d.dim _ fun m₁ hm₁ => sumOver_congr d.dim _ fun m₂ _ => hval m₁ m₂ hm₁]
    rw [sumOver_congr d.dim _ fun m₁ _ => sumOver_mul_right_word (w := Z) _ _]
    rw [sumOver_delta_right d.dim _ x₁ hx1 (fun m₁ => sumOver d.dim Z fun m₂ =>
      capMap Z [] (m₁ ++ m₂) * (if r' = p then 1 else 0) * (if m₂ = x₂ then 1 else 0))]
    rw [sumOver_delta_right d.dim Z x₂ hx3 (fun m₂ => capMap Z [] (x₁ ++ m₂) * (if r' = p then 1 else 0))]
    rw [nfCapMap_nil_append (by rw [lx1])]
    simp only [capMap, true_and, List.length_cons]
    have t1 : (x₁ ++ p :: r' :: x₂).take (Z.length + 1) = x₁ ++ [p] := by
      rw [← lx1, List.take_append, List.take_of_length_le (by omega), show x₁.length + 1 - x₁.length = 1 by omega]
      rfl
    have t2 : (x₁ ++ p :: r' :: x₂).drop (Z.length + 1) = r' :: x₂ := by
      rw [← lx1, List.drop_append, List.drop_of_length_le (by omega), show x₁.length + 1 - x₁.length = 1 by omega]
      rfl
    rw [t1, t2]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.cons.injEq]
    by_cases e1 : x₂ = x₁.reverse <;> by_cases e3 : r' = p <;> simp [e1, e3]

/-- **The cap of a term has the normal form**: the cap is applied to its map. -/
theorem term_cap {u Z v : Word} {τ : NFTerm} (hτ : d.Term (u ++ (WordNode.dualWord Z ++ Z ++ v)) τ) :
    d.IsNF (u ++ v) (capState d.dim u Z (τ.state d.dim d.vac)) := by
  obtain ⟨hB, hA, hG, hN⟩ := hτ
  have hC : d.GenMap (u ++ (WordNode.dualWord Z ++ Z ++ v)) (u ++ v) (capOp u Z) :=
    gen_cast (L.gen_tensor (L.gen_id u) (L.gen_tensor (L.gen_capMap Z) (L.gen_id v))) rfl (by simp)
  have hCn : ∀ sh, IsNaturalMap d.dim d.q (d.pass sh) (u ++ (WordNode.dualWord Z ++ Z ++ v)) (u ++ v)
      (capOp u Z) := fun sh => by
    have := isNaturalMap_tensor (isNaturalMap_identity (dim := d.dim) (n := d.q) (h := d.pass sh) u)
      (isNaturalMap_tensor (L.capMap_natural Z sh) (isNaturalMap_identity (dim := d.dim) (n := d.q) (h := d.pass sh) v))
    rw [show u ++ ([] ++ v) = u ++ v by simp] at this
    exact this
  refine ⟨[⟨τ.B, τ.A, compMap d.dim (u ++ (WordNode.dualWord Z ++ Z ++ v)) τ.J (capOp u Z)⟩], fun l hl => ?_,
    fun σ hσ => ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← sumOver_capOp d.dim hl]
    simp only [NFTerm.state, NFTerm.word, compMap]
    refine Eq.trans (sumOver_congr d.dim _ fun m _ => (sumOver_mul_left d.dim _ _ _).symm) ?_
    rw [sumOver_comm (dim := d.dim)]
    refine sumOver_congr d.dim _ fun ba _ => ?_
    rw [← sumOver_mul_right_word]
    exact sumOver_congr d.dim _ fun m _ => by ring
  · rw [List.mem_singleton] at hσ
    subst hσ
    exact ⟨hB, hA, L.gen_comp hG hC, fun sh => isNaturalMap_comp (hN sh) (hCn sh)⟩

/-- **The normal form is closed under the genuine cap of a word in the middle.** -/
theorem isNF_cap {u Z v : Word} {t : List ℕ → ℂ} (ht : d.IsNF (u ++ (WordNode.dualWord Z ++ Z ++ v)) t) :
    d.IsNF (u ++ v) (capState d.dim u Z t) := by
  obtain ⟨T, eT, gT⟩ := ht
  refine (NFData.IsNF.listSum T (fun τ => capState d.dim u Z (τ.state d.dim d.vac))
    fun τ hτ => L.term_cap (gT τ hτ)).congr fun l hl => ?_
  simp only [capState]
  rw [← nfSumOver_listSum]
  refine sumOver_congr d.dim Z fun z hz => ?_
  have v1 := Valid.take_append hl
  have v3 := Valid.drop_append hl
  rw [eT _ (nfValid_append v1 (nfValid_append (nfValid_append (valid_dualWord_reverse hz) hz) v3))]

end NFLaws

end SymPlGH.Decision.Even.Open
