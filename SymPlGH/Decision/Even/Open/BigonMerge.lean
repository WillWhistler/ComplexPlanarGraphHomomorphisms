module

public import SymPlGH.Decision.Even.Open.HostVisitStep

/-!
# The merge of a white bigon between two frames

Theorem 14.10, the end of its proof (`h^W_{zx} h^W_{z'x} = [z=z'] h^W_{zx}`, and on each matrix coefficient
`S` of `Γ_W(Y)`, `Tr(P_z Q_y X) Tr(Q_y P_z S) = q⁻¹ Tr(Q_y X P_z S)`), on the open state, once the host visit
has made the deleted corner `Q` of `y` bare. The vertex `x` has the root strip of its visit (word `W`, first
side `a` read by the disk) above a COPY vertex whose first child is the stack on the stem of the deleted corner `P`
(word `V`, first sides `c` read by the disk, second sides `d` read by the face beyond the stem). The disk reads `a` and
`c` through an old map `O : W → V^∨` natural for the passage of `L` (Theorem 42.1, the `L` vacuum having left through
the gate of `R`).

Summed over the colour of the deleted `P` and over the indices of `c` and `a`, the naturality `h^{V^∨} O = O h^W` brings
the passage of the stack onto `W`, where it meets the root strip in the column of the root colour of `x`: the column is
orthogonal, so the deleted `P` takes the colour of the surviving one, and the two host traces merge with the factor
`q⁻¹` (rank one). The stack, the two deleted corners and the disk leave; the face beyond the deleted `P` reads `a`
through `O` where it read `d`.

* `assign_map_self`, `sumVars_block`, `sumVars_block_rev`, `sumVars_three`: sums over blocks of names are sums over the
  assignments of words.
* `sumVars_surgery_drop`: the surgery of a value that removes corner names and legs.
* `bigonMerge_core`: the identity on assignments.
* `BigonMergeStep`, `BigonMergeStep.value_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Blocks of names -/

/-- The sum of zero over names. -/
theorem sumVars_zero (range : ℕ → ℕ) : ∀ (ns : List ℕ) (base : ℕ → ℕ), sumVars range ns (fun _ => 0) base = 0
  | [], _ => rfl
  | n :: ns, base => by simp only [sumVars, sumVars_zero range ns, Finset.sum_const_zero]

/-- The assignment of the names of a list by the values of a function on them reads that function there. -/
theorem assign_map_self (f : ℕ → ℕ) :
    ∀ (base : ℕ → ℕ) (ns : List ℕ), ns.Nodup → ∀ m ∈ ns, assign base ns (ns.map f) m = f m
  | _, [], _, m, hm => absurd hm List.not_mem_nil
  | base, n :: ns, hnd, m, hm => by
      have hn := List.nodup_cons.mp hnd
      simp only [List.map_cons, assign]
      by_cases e : m ∈ ns
      · exact assign_map_self f _ ns hn.2 m e
      · have hmn : m = n := by
          rcases List.mem_cons.mp hm with h | h
          · exact h
          · exact absurd h e
        subst hmn
        rw [assign_of_not_mem _ ns _ e, Function.update_self]

/-- **A block of names read in order is a word**: the sum over the names `ns` of an integrand reading them in order is
the sum over the assignments of a word of their dimensions. -/
theorem sumVars_block (dim : ℕ → ℕ) (ltr : ℕ → Letter) (ns : List ℕ) (hnd : ns.Nodup) (V : Word)
    (hV : ns.map (fun m => (ltr m).1) = V.map Prod.fst) (F : List ℕ → ℂ) (base : ℕ → ℕ) :
    sumVars (fun m => dim (ltr m).1) ns (fun ℓ => F (ns.map ℓ)) base = sumOver dim V F := by
  rw [sumVars_eq_sumOver dim ltr ns _ base,
    sumOver_eq_of_fst dim (ns.map ltr) V (by rw [List.map_map]; exact hV)]
  refine sumOver_congr' dim V fun l vl => ?_
  have hl : l.length = ns.length := by
    rw [← vl.length_eq, ← length_eq_of_dims ltr hV]
  rw [map_assign base ns l hnd hl]

/-- **A block of names read backwards is a word**: the same, the integrand reading the names in reverse order. -/
theorem sumVars_block_rev (dim : ℕ → ℕ) (ltr : ℕ → Letter) (ns : List ℕ) (hnd : ns.Nodup) (V : Word)
    (hV : ns.map (fun m => (ltr m).1) = (V.map Prod.fst).reverse) (F : List ℕ → ℂ) (base : ℕ → ℕ) :
    sumVars (fun m => dim (ltr m).1) ns (fun ℓ => F (ns.map ℓ).reverse) base = sumOver dim V F := by
  rw [sumVars_perm _ (List.reverse_perm ns).symm hnd]
  have h := sumVars_block dim ltr ns.reverse (List.nodup_reverse.mpr hnd) V
    (by rw [List.map_reverse, hV, List.reverse_reverse]) F base
  rw [← h]
  exact sumVars_congr _ _ _ _ _ fun ℓ => by rw [List.map_reverse]

/-- **Three blocks of names are three words**: the first two read backwards, the third in order. -/
theorem sumVars_three (dim : ℕ → ℕ) (ltr : ℕ → Letter) (d a c : List ℕ) (hnd : (d ++ (a ++ c)).Nodup)
    (Wd Wa Wc : Word) (hd : d.map (fun m => (ltr m).1) = (Wd.map Prod.fst).reverse)
    (ha : a.map (fun m => (ltr m).1) = (Wa.map Prod.fst).reverse) (hc : c.map (fun m => (ltr m).1) = Wc.map Prod.fst)
    (F : List ℕ → List ℕ → List ℕ → ℂ) (ℓ : ℕ → ℕ) :
    sumVars (fun m => dim (ltr m).1) (d ++ (a ++ c))
        (fun ℓ₃ => F (d.map ℓ₃).reverse (a.map ℓ₃).reverse (c.map ℓ₃)) ℓ =
      sumOver dim Wd (fun δ => sumOver dim Wa (fun α => sumOver dim Wc (fun γ => F δ α γ))) := by
  have ndd : d.Nodup := (List.nodup_append.mp hnd).1
  have ndac : (a ++ c).Nodup := (List.nodup_append.mp hnd).2.1
  have nda : a.Nodup := (List.nodup_append.mp ndac).1
  have ndc : c.Nodup := (List.nodup_append.mp ndac).2.1
  have dd : ∀ m ∈ d, m ∉ a ++ c := fun m hm hm' => (List.nodup_append.mp hnd).2.2 m hm m hm' rfl
  have dac : ∀ m ∈ a, m ∉ c := fun m hm hm' => (List.nodup_append.mp ndac).2.2 m hm m hm' rfl
  -- the innermost block `c`
  have inner : ∀ ℓ₂ : ℕ → ℕ, sumVars (fun m => dim (ltr m).1) c
      (fun ℓ₃ => F (d.map ℓ₃).reverse (a.map ℓ₃).reverse (c.map ℓ₃)) ℓ₂ =
        sumOver dim Wc (fun γ => F (d.map ℓ₂).reverse (a.map ℓ₂).reverse γ) := by
    intro ℓ₂
    rw [sumVars_congr_on _ c _ (fun ℓ₃ => F (d.map ℓ₂).reverse (a.map ℓ₂).reverse (c.map ℓ₃)) ℓ₂ fun ℓ₃ hv₃ => by
      rw [List.map_congr_left fun m hm => hv₃.2 m (fun hm' => dd m hm (List.mem_append_right _ hm')),
        List.map_congr_left fun m hm => hv₃.2 m (dac m hm)]]
    exact sumVars_block dim ltr c ndc Wc hc _ ℓ₂
  -- the middle block `a`
  have middle : ∀ ℓ₁ : ℕ → ℕ, sumVars (fun m => dim (ltr m).1) a (fun ℓ₂ => sumVars (fun m => dim (ltr m).1) c
      (fun ℓ₃ => F (d.map ℓ₃).reverse (a.map ℓ₃).reverse (c.map ℓ₃)) ℓ₂) ℓ₁ =
        sumOver dim Wa (fun α => sumOver dim Wc (fun γ => F (d.map ℓ₁).reverse α γ)) := by
    intro ℓ₁
    rw [sumVars_congr_on _ a _ (fun ℓ₂ => sumOver dim Wc (fun γ => F (d.map ℓ₁).reverse (a.map ℓ₂).reverse γ)) ℓ₁
      fun ℓ₂ hv₂ => by
        rw [inner ℓ₂, List.map_congr_left fun m hm => hv₂.2 m (fun hm' => dd m hm (List.mem_append_left _ hm'))]]
    exact sumVars_block_rev dim ltr a nda Wa ha (fun α => sumOver dim Wc (fun γ => F (d.map ℓ₁).reverse α γ)) ℓ₁
  rw [sumVars_append, sumVars_congr _ d _ _ ℓ fun ℓ₁ => by rw [sumVars_append, middle ℓ₁]]
  exact sumVars_block_rev dim ltr d ndd Wd hd
    (fun δ => sumOver dim Wa (fun α => sumOver dim Wc (fun γ => F δ α γ))) ℓ

/-! ### The surgery of a value that removes names -/

/-- **The surgery of a value that removes corner names and legs**: the colours of the names `gone` and the indices of
the legs `rem` leave the sum, and the legs `both` are summed on both sides, when at every visited assignment of the
other names the two sums agree up to the scalar `s`. -/
theorem sumVars_surgery_drop (q : ℕ) (ldim ldim' : ℕ → ℕ)
    (corners corners' gone legs legs' others both rem : List ℕ)
    (hc : corners.Perm (gone ++ corners')) (hcnd : corners.Nodup)
    (hl : legs.Perm (others ++ (both ++ rem))) (hlnd : legs.Nodup) (hl' : legs'.Perm (others ++ both))
    (hld : ∀ n ∈ legs', ldim' n = ldim n) (I I' : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) (s : ℂ) (base lbase : ℕ → ℕ)
    (hpt : ∀ κ ℓ, Visits (fun _ => q) corners' base κ → Visits ldim others lbase ℓ →
      sumVars (fun _ => q) gone (fun κ₁ => sumVars ldim (both ++ rem) (I κ₁) ℓ) κ =
        s * sumVars ldim both (I' κ) ℓ) :
    sumVars (fun _ => q) corners (fun κ => sumVars ldim legs (I κ) lbase) base =
      s * sumVars (fun _ => q) corners' (fun κ => sumVars ldim' legs' (I' κ) lbase) base := by
  have nd₁ : (others ++ (both ++ rem)).Nodup := hl.nodup_iff.mp hlnd
  have nd₂ : (others ++ both).Nodup := by
    have : (others ++ both ++ rem).Nodup := by rwa [List.append_assoc]
    exact (List.nodup_append.mp this).1
  rw [sumVars_perm _ hc hcnd, sumVars_append, sumVars_disjoint_comm _ gone corners' (hc.nodup_iff.mp hcnd),
    ← sumVars_mul_left]
  refine sumVars_congr_on _ corners' _ _ base fun κ hκ => ?_
  rw [sumVars_perm _ hl' (hl'.nodup_iff.mpr nd₂), sumVars_congr_range ldim' ldim (others ++ both)
    (fun n hn => hld n (hl'.mem_iff.mpr hn)), sumVars_append, ← sumVars_mul_left]
  have e : ∀ κ₁, sumVars ldim legs (I κ₁) lbase =
      sumVars ldim others (fun ℓ => sumVars ldim (both ++ rem) (I κ₁) ℓ) lbase := fun κ₁ => by
    rw [sumVars_perm _ hl hlnd, sumVars_append]
  simp only [e]
  rw [sumVars_sumVars_comm]
  exact sumVars_congr_on _ others _ _ lbase fun ℓ hℓ => hpt κ ℓ hκ hℓ

/-! ### The identity on assignments -/

section Core

variable {Kt : OpenKit} (hH : Kt.H.IsHadamard) {letters : List ℕ}
  (ML : MagicBlocks Kt.dim letters Kt.q (Kt.pass false))

/-- A sum over the assignments of a word of a finite combination. -/
theorem sumOver_sum_mul (dim : ℕ → ℕ) (w : Word) {m : ℕ} (K : Fin m → ℂ) (g : Fin m → List ℕ → ℂ) :
    sumOver dim w (fun l => ∑ i : Fin m, K i * g i l) = ∑ i : Fin m, K i * sumOver dim w (g i) := by
  rw [sumOver_finset_sum_gen]
  exact Finset.sum_congr rfl fun i _ => sumOver_mul_left dim w (K i) (g i)

include hH ML in
/-- **The merge of a white bigon on assignments** (Theorem 14.10): `δ` the assignment of the second
sides of the stack of
the deleted `P` (read on `V^∨`), `α` that of the first side of the root strip of `x` (on `W`), `γ` that of the first
sides of the stack (on `V^∨`); `O` the old map `W → V^∨`, natural for the passage of `L`; `x'` the root colour of `x`,
`y` that of `y`, which the bare deleted `Q` reads; `z` the colour of the deleted `P`. -/
theorem bigonMerge_core (W V : Word) (old : MagicBlocks.OnWord letters W)
    (mateV : ∀ x ∈ V, ∀ j i a b, Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a)
    (O : List ℕ → List ℕ → ℂ) (nat : IsNaturalMap Kt.dim Kt.q (Kt.pass false) W (WordNode.dualWord V) O)
    (x' y : ℕ) (hx' : x' < Kt.q) (hy : y < Kt.q) (B : List ℕ) (vB : Valid Kt.dim W B) (Ψ : ℕ → ℂ)
    (R : List ℕ → ℂ) (X Y : Matrix (Fin Kt.q) (Fin Kt.q) ℂ) :
    ∑ z : Fin Kt.q, sumOver Kt.dim (WordNode.dualWord V) (fun δ => sumOver Kt.dim W (fun α =>
      sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
        (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W x' x.val α B *
          wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * Ψ x.val) *
        (Matrix.trace (Qc Kt.H ⟨y, hy⟩ * Pc ⟨x', hx'⟩ * Y) * Matrix.trace (Pc z * Qc Kt.H ⟨y, hy⟩ * X)) *
        (O γ α * R δ)))) =
    (Kt.q : ℂ)⁻¹ * sumOver Kt.dim W (fun α =>
      (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W x' x.val α B * Ψ x.val) *
        Matrix.trace (Qc Kt.H ⟨y, hy⟩ * X * Pc ⟨x', hx'⟩ * Y) *
        sumOver Kt.dim (WordNode.dualWord V) (fun δ => O δ α * R δ)) := by
  have lenU : (WordNode.dualWord V).length = V.length := by simp [WordNode.dualWord]
  -- the stack read through the mates
  have dual : ∀ (x z : Fin Kt.q) (γ δ : List ℕ), Valid Kt.dim (WordNode.dualWord V) γ →
      Valid Kt.dim (WordNode.dualWord V) δ →
      wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse =
        wordBlock Kt.q (Kt.pass false) (WordNode.dualWord V) z.val x.val δ γ := by
    intro x z γ δ vγ vδ
    have h := wordBlock_dualWord Kt.q (Kt.pass false) V mateV z.val x.val δ.reverse γ.reverse z.isLt x.isLt
      (by rw [List.length_reverse, ← vδ.length_eq, lenU]) (by rw [List.length_reverse, ← vγ.length_eq, lenU])
    simp only [List.reverse_reverse] at h
    exact h.symm
  -- the column of the root colour of `x`: naturality, then orthogonality
  have col : ∀ (x z : Fin Kt.q) (δ : List ℕ), Valid Kt.dim (WordNode.dualWord V) δ →
      sumOver Kt.dim W (fun α => wordBlock Kt.q (Kt.pass false) W x' x.val α B *
        sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
          wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * O γ α)) =
      if z.val = x' then sumOver Kt.dim W (fun α' => O δ α' * wordBlock Kt.q (Kt.pass false) W x' x.val α' B)
      else 0 := by
    intro x z δ vδ
    have e₁ : ∀ α, Valid Kt.dim W α → sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
        wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * O γ α) =
        sumOver Kt.dim W (fun α' => O δ α' * wordBlock Kt.q (Kt.pass false) W z.val x.val α' α) := by
      intro α vα
      rw [← nat x.val z.val x.isLt z.isLt δ α vδ vα]
      exact sumOver_congr _ _ fun γ vγ => by rw [dual x z γ δ vγ vδ]
    have e₂ : sumOver Kt.dim W (fun α => wordBlock Kt.q (Kt.pass false) W x' x.val α B *
        sumOver Kt.dim W (fun α' => O δ α' * wordBlock Kt.q (Kt.pass false) W z.val x.val α' α)) =
        sumOver Kt.dim W (fun α' => O δ α' * sumOver Kt.dim W (fun α =>
          wordBlock Kt.q (Kt.pass false) W z.val x.val α' α * wordBlock Kt.q (Kt.pass false) W x' x.val α B)) := by
      calc _ = sumOver Kt.dim W (fun α => sumOver Kt.dim W (fun α' => wordBlock Kt.q (Kt.pass false) W x' x.val α B *
              (O δ α' * wordBlock Kt.q (Kt.pass false) W z.val x.val α' α))) :=
            sumOver_congr _ _ fun α _ => (sumOver_mul_left Kt.dim W _ _).symm
        _ = sumOver Kt.dim W (fun α' => sumOver Kt.dim W (fun α => wordBlock Kt.q (Kt.pass false) W x' x.val α B *
              (O δ α' * wordBlock Kt.q (Kt.pass false) W z.val x.val α' α))) := sumOver_comm Kt.dim W W _
        _ = _ := sumOver_congr _ _ fun α' _ => by
            rw [← sumOver_mul_left]
            exact sumOver_congr _ _ fun α _ => by ring
    have e₃ : ∀ α', Valid Kt.dim W α' → sumOver Kt.dim W (fun α =>
        wordBlock Kt.q (Kt.pass false) W z.val x.val α' α * wordBlock Kt.q (Kt.pass false) W x' x.val α B) =
        if z.val = x' then wordBlock Kt.q (Kt.pass false) W x' x.val α' B else 0 := by
      intro α' vα'
      have h := MagicBlocks.wordBlock_orthogonal ML W old x.val z.val x' x.isLt α' B vα' vB
      rw [h]
      by_cases e : z.val = x'
      · rw [ite_eq_left e, ite_eq_left e, e]
      · rw [ite_eq_right e, ite_eq_right e]
    rw [sumOver_congr _ _ fun α vα => by rw [e₁ α vα], e₂]
    by_cases e : z.val = x'
    · rw [ite_eq_left e]
      exact sumOver_congr _ _ fun α' vα' => by rw [e₃ α' vα', ite_eq_left e]
    · rw [ite_eq_right e, ← sumOver_zero' Kt.dim W]
      exact sumOver_congr _ _ fun α' vα' => by rw [e₃ α' vα', ite_eq_right e, mul_zero]
  -- the rank one of the two corners `P`
  have rank : Matrix.trace (Qc Kt.H ⟨y, hy⟩ * Pc ⟨x', hx'⟩ * Y) * Matrix.trace (Pc ⟨x', hx'⟩ * Qc Kt.H ⟨y, hy⟩ * X) =
      (Kt.q : ℂ)⁻¹ * Matrix.trace (Qc Kt.H ⟨y, hy⟩ * X * Pc ⟨x', hx'⟩ * Y) := by
    rw [mul_comm, show Matrix.trace (Pc ⟨x', hx'⟩ * Qc Kt.H ⟨y, hy⟩ * X) =
        Matrix.trace (Qc Kt.H ⟨y, hy⟩ * X * Pc ⟨x', hx'⟩) by rw [Matrix.mul_assoc, Matrix.trace_mul_comm],
      show Matrix.trace (Qc Kt.H ⟨y, hy⟩ * Pc ⟨x', hx'⟩ * Y) =
        Matrix.trace (Pc ⟨x', hx'⟩ * Y * Qc Kt.H ⟨y, hy⟩) by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]]
    exact trace_QAP_mul_trace_PBQ hH ⟨y, hy⟩ ⟨x', hx'⟩ X Y
  set T₁ := Matrix.trace (Qc Kt.H ⟨y, hy⟩ * Pc ⟨x', hx'⟩ * Y) with hT₁
  set T₃ := Matrix.trace (Qc Kt.H ⟨y, hy⟩ * X * Pc ⟨x', hx'⟩ * Y) with hT₃
  -- the inner double sum at a colour `z` and an assignment `δ`
  have step : ∀ (z : Fin Kt.q) (δ : List ℕ), Valid Kt.dim (WordNode.dualWord V) δ →
      sumOver Kt.dim W (fun α => sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
        (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W x' x.val α B *
          wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * Ψ x.val) *
        (T₁ * Matrix.trace (Pc z * Qc Kt.H ⟨y, hy⟩ * X)) * (O γ α * R δ))) =
      ∑ x : Fin Kt.q, (T₁ * Matrix.trace (Pc z * Qc Kt.H ⟨y, hy⟩ * X) * R δ * Ψ x.val) *
        (if z.val = x' then sumOver Kt.dim W (fun α' => O δ α' * wordBlock Kt.q (Kt.pass false) W x' x.val α' B)
          else 0) := by
    intro z δ vδ
    set T₂ := Matrix.trace (Pc z * Qc Kt.H ⟨y, hy⟩ * X) with hT₂
    calc _ = sumOver Kt.dim W (fun α => sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
            ∑ x : Fin Kt.q, (T₁ * T₂ * R δ * Ψ x.val) * (wordBlock Kt.q (Kt.pass false) W x' x.val α B *
              (wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * O γ α)))) := by
          refine sumOver_congr _ _ fun α _ => sumOver_congr _ _ fun γ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : Fin Kt.q, (T₁ * T₂ * R δ * Ψ x.val) * sumOver Kt.dim W (fun α =>
            wordBlock Kt.q (Kt.pass false) W x' x.val α B * sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
              wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * O γ α)) := by
          have e : ∀ α, sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
              ∑ x : Fin Kt.q, (T₁ * T₂ * R δ * Ψ x.val) * (wordBlock Kt.q (Kt.pass false) W x' x.val α B *
                (wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * O γ α))) =
              ∑ x : Fin Kt.q, (T₁ * T₂ * R δ * Ψ x.val) * (wordBlock Kt.q (Kt.pass false) W x' x.val α B *
                sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
                  wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * O γ α)) := fun α => by
            rw [sumOver_sum_mul]
            exact Finset.sum_congr rfl fun x _ => by rw [sumOver_mul_left]
          simp only [e]
          rw [sumOver_sum_mul]
      _ = _ := Finset.sum_congr rfl fun x _ => by rw [col x z δ vδ]
  -- the left side
  have lhs : ∑ z : Fin Kt.q, sumOver Kt.dim (WordNode.dualWord V) (fun δ => sumOver Kt.dim W (fun α =>
      sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
        (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W x' x.val α B *
          wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * Ψ x.val) *
        (T₁ * Matrix.trace (Pc z * Qc Kt.H ⟨y, hy⟩ * X)) * (O γ α * R δ)))) =
      sumOver Kt.dim (WordNode.dualWord V) (fun δ => ∑ x : Fin Kt.q, ((Kt.q : ℂ)⁻¹ * T₃ * R δ * Ψ x.val) *
        sumOver Kt.dim W (fun α' => O δ α' * wordBlock Kt.q (Kt.pass false) W x' x.val α' B)) := by
    rw [Finset.sum_congr rfl fun z _ => sumOver_congr _ _ fun δ vδ => step z δ vδ, ← sumOver_finset_sum_gen]
    refine sumOver_congr _ _ fun δ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ⟨x', hx'⟩ (fun z _ hz => by
        have : ¬ z.val = x' := fun e => hz (Fin.ext e)
        rw [ite_eq_right this, mul_zero]) (by simp), ite_eq_left rfl, ← rank]
  -- the right side
  have rhs : (Kt.q : ℂ)⁻¹ * sumOver Kt.dim W (fun α =>
      (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W x' x.val α B * Ψ x.val) * T₃ *
        sumOver Kt.dim (WordNode.dualWord V) (fun δ => O δ α * R δ)) =
      sumOver Kt.dim (WordNode.dualWord V) (fun δ => ∑ x : Fin Kt.q, ((Kt.q : ℂ)⁻¹ * T₃ * R δ * Ψ x.val) *
        sumOver Kt.dim W (fun α' => O δ α' * wordBlock Kt.q (Kt.pass false) W x' x.val α' B)) := by
    have e : ∀ α δ, ∑ x : Fin Kt.q, ((Kt.q : ℂ)⁻¹ * T₃ * R δ * Ψ x.val) *
        (O δ α * wordBlock Kt.q (Kt.pass false) W x' x.val α B) =
        ((Kt.q : ℂ)⁻¹ * T₃ * ∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W x' x.val α B * Ψ x.val) *
          (O δ α * R δ) := by
      intro α δ
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    symm
    calc _ = sumOver Kt.dim (WordNode.dualWord V) (fun δ => sumOver Kt.dim W (fun α =>
            ∑ x : Fin Kt.q, ((Kt.q : ℂ)⁻¹ * T₃ * R δ * Ψ x.val) *
              (O δ α * wordBlock Kt.q (Kt.pass false) W x' x.val α B))) :=
          sumOver_congr _ _ fun δ _ => (sumOver_sum_mul Kt.dim W _ _).symm
      _ = sumOver Kt.dim W (fun α => sumOver Kt.dim (WordNode.dualWord V) (fun δ =>
            ∑ x : Fin Kt.q, ((Kt.q : ℂ)⁻¹ * T₃ * R δ * Ψ x.val) *
              (O δ α * wordBlock Kt.q (Kt.pass false) W x' x.val α B))) := sumOver_comm Kt.dim _ _ _
      _ = sumOver Kt.dim W (fun α =>
            ((Kt.q : ℂ)⁻¹ * T₃ * ∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W x' x.val α B * Ψ x.val) *
              sumOver Kt.dim (WordNode.dualWord V) (fun δ => O δ α * R δ)) := by
          refine sumOver_congr _ _ fun α _ => ?_
          rw [← sumOver_mul_left]
          exact sumOver_congr _ _ fun δ _ => e α δ
      _ = _ := by
          rw [← sumOver_mul_left]
          exact sumOver_congr _ _ fun α _ => by ring
  rw [lhs, rhs]

end Core

/-! ### The merge between two frames -/

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- **The merge of a white bigon between two frames** (Theorem 14.10, the last step of (WB), after the host visit): the
deleted corners `kz` (the `P` of `x`, in the face `F₂`) and `kb` (the `Q` of `y`, in the face `F₁`, bare: it reads the
root colour of `y`) leave the corners; the stack of `kz` (word `V`, sides `c` and `d`) leaves the root tree of `x`,
whose root strip (word `W`, sides `a` and `b`) stays; the two black faces `Tr(Q_{kb} P_{nx} Y)` and
`Tr(P_{kz} Q_{ny} X)` merge into `Tr(Q_{ny} X P_{nx} Y)`; the disk, which reads `a` and `c` through `O`, leaves, and
the face beyond the stem of `kz`, which read `d`, reads `a` through `O`. `Ψ` is the rest of the vertex trees at the
colour below the root strip of `x`, `Rh` the other hosts, `Rd` the other regions and the outer content; they do not
read the removed names. The vertex trees before the merge are read at colours of the corners below `Kt.q` (`vert`). -/
structure BigonMergeStep (Kt : OpenKit) (W V : Word) (fr fr' : Frame D) where
  kz : ℕ
  kb : ℕ
  nx : ℕ
  ny : ℕ
  a : List ℕ
  b : List ℕ
  c : List ℕ
  d : List ℕ
  others : List ℕ
  O : List ℕ → List ℕ → ℂ
  Ψ : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  X : (ℕ → ℕ) → (ℕ → ℕ) → Matrix (Fin Kt.q) (Fin Kt.q) ℂ
  Y : (ℕ → ℕ) → (ℕ → ℕ) → Matrix (Fin Kt.q) (Fin Kt.q) ℂ
  Rh : (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  Rd : (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  corners_perm : fr.corners.Perm ([kz, kb] ++ fr'.corners)
  corners_nodup : fr.corners.Nodup
  nx_mem : nx ∈ fr'.corners
  ny_mem : ny ∈ fr'.corners
  legs_perm : fr.legs.Perm (others ++ (a ++ (c ++ d)))
  legs_nodup : fr.legs.Nodup
  legs'_perm : fr'.legs.Perm (others ++ a)
  ltr' : ∀ n ∈ fr'.legs, fr'.ltr n = fr.ltr n
  b_others : ∀ m ∈ b, m ∈ others
  dims_a : a.map (fun m => (fr.ltr m).1) = (W.map Prod.fst).reverse
  dims_b : b.map (fun m => (fr.ltr m).1) = W.map Prod.fst
  dims_c : c.map (fun m => (fr.ltr m).1) = (V.map Prod.fst).reverse
  dims_d : d.map (fun m => (fr.ltr m).1) = V.map Prod.fst
  vert : ∀ κ ℓ : ℕ → ℕ, (∀ k ∈ fr.corners, κ k < Kt.q) →
    fr.vertexProd Kt κ ℓ = (if κ ny = κ kb then 1 else 0) * ∑ x : Fin Kt.q,
      wordBlock Kt.q (Kt.pass false) W (κ nx) x.val (a.map ℓ).reverse (b.map ℓ) *
        wordBlock Kt.q (Kt.pass false) V x.val (κ kz) (c.map ℓ).reverse (d.map ℓ) * Ψ x.val κ ℓ
  vert' : ∀ κ ℓ : ℕ → ℕ, fr'.vertexProd Kt κ ℓ = ∑ x : Fin Kt.q,
    wordBlock Kt.q (Kt.pass false) W (κ nx) x.val (a.map ℓ).reverse (b.map ℓ) * Ψ x.val κ ℓ
  host : ∀ κ ℓ : ℕ → ℕ, fr.hostProd Kt κ ℓ =
    Matrix.trace (cornerAt Kt true (κ kb) * cornerAt Kt false (κ nx) * Y κ ℓ) *
      Matrix.trace (cornerAt Kt false (κ kz) * cornerAt Kt true (κ ny) * X κ ℓ) * Rh κ ℓ
  host' : ∀ κ ℓ : ℕ → ℕ, fr'.hostProd Kt κ ℓ =
    Matrix.trace (cornerAt Kt true (κ ny) * X κ ℓ * cornerAt Kt false (κ nx) * Y κ ℓ) * Rh κ ℓ
  region : ∀ κ ℓ : ℕ → ℕ, fr.regionProd ℓ * fr.outerVal Kt κ ℓ = O (c.map ℓ) (a.map ℓ).reverse * Rd κ ℓ
  region' : ∀ κ ℓ : ℕ → ℕ, fr'.regionProd ℓ * fr'.outerVal Kt κ ℓ =
    sumVars (fr.ldim Kt) d (fun ℓ₁ => O (d.map ℓ₁).reverse (a.map ℓ₁).reverse * Rd κ ℓ₁) ℓ
  off : ∀ κ κ' ℓ ℓ' : ℕ → ℕ, (∀ m, m ∉ [kz, kb] → κ m = κ' m) → (∀ m, m ∉ a ++ (c ++ d) → ℓ m = ℓ' m) →
    (∀ x, Ψ x κ ℓ = Ψ x κ' ℓ') ∧ X κ ℓ = X κ' ℓ' ∧ Y κ ℓ = Y κ' ℓ' ∧ Rh κ ℓ = Rh κ' ℓ'
  Rd_off : ∀ κ κ' ℓ ℓ' : ℕ → ℕ, (∀ m, m ∉ [kz, kb] → κ m = κ' m) → (∀ m, m ∉ a ++ c → ℓ m = ℓ' m) →
    Rd κ ℓ = Rd κ' ℓ'

namespace BigonMergeStep

variable {W V : Word} {fr fr' : Frame D} (st : BigonMergeStep Kt W V fr fr')

include st in
/-- **The value of the merge** (Theorem 14.10, (WB)): the merge multiplies the value by `q`, one black face fewer. -/
theorem value_eq (hH : Kt.H.IsHadamard) {letters : List ℕ} (ML : MagicBlocks Kt.dim letters Kt.q (Kt.pass false))
    (old : MagicBlocks.OnWord letters W)
    (mateV : ∀ x ∈ V, ∀ j i a b, Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a)
    (nat : IsNaturalMap Kt.dim Kt.q (Kt.pass false) W (WordNode.dualWord V) st.O) (m₁ m₂ : ℕ) :
    fr.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * fr'.value Kt m₁ m₂ := by
  -- the names
  have hcn : ([st.kz, st.kb] ++ fr'.corners).Nodup := st.corners_perm.nodup_iff.mp st.corners_nodup
  have hzb : st.kz ≠ st.kb := by
    intro e
    have := (List.nodup_append.mp hcn).1
    simp [e] at this
  have hgone : ∀ m ∈ fr'.corners, m ≠ st.kz ∧ m ≠ st.kb := fun m hm =>
    ⟨fun e => (List.nodup_append.mp hcn).2.2 st.kz (by simp) m hm e.symm,
      fun e => (List.nodup_append.mp hcn).2.2 st.kb (by simp) m hm e.symm⟩
  have hln : (st.others ++ (st.a ++ (st.c ++ st.d))).Nodup := st.legs_perm.nodup_iff.mp st.legs_nodup
  have nacd : (st.a ++ (st.c ++ st.d)).Nodup := (List.nodup_append.mp hln).2.1
  have oth : ∀ m ∈ st.others, m ∉ st.a ++ (st.c ++ st.d) := fun m hm hm' =>
    (List.nodup_append.mp hln).2.2 m hm m hm' rfl
  have nda : st.a.Nodup := (List.nodup_append.mp nacd).1
  have ncd : (st.c ++ st.d).Nodup := (List.nodup_append.mp nacd).2.1
  have ndd : st.d.Nodup := (List.nodup_append.mp ncd).2.1
  have adisj : ∀ m ∈ st.a, m ∉ st.c ++ st.d := fun m hm hm' => (List.nodup_append.mp nacd).2.2 m hm m hm' rfl
  have hperm : (st.a ++ (st.c ++ st.d)).Perm (st.d ++ (st.a ++ st.c)) :=
    List.perm_iff_count.mpr fun n => by simp only [List.count_append]; omega
  have ndac : (st.d ++ (st.a ++ st.c)).Nodup := hperm.nodup_iff.mp nacd
  have hld : fr.ldim Kt = fun m => Kt.dim (fr.ltr m).1 := rfl
  have dimsU_c : st.c.map (fun m => (fr.ltr m).1) = (WordNode.dualWord V).map Prod.fst := by
    rw [map_fst_dualWord, st.dims_c]
  have dimsU_d : st.d.map (fun m => (fr.ltr m).1) = ((WordNode.dualWord V).map Prod.fst).reverse := by
    rw [map_fst_dualWord, List.reverse_reverse, st.dims_d]
  unfold Frame.value
  refine sumVars_surgery_drop Kt.q (fr.ldim Kt) (fr'.ldim Kt) fr.corners fr'.corners [st.kz, st.kb] fr.legs
    fr'.legs st.others st.a (st.c ++ st.d) st.corners_perm st.corners_nodup st.legs_perm st.legs_nodup
    st.legs'_perm (fun n hn => by simp only [Frame.ldim, st.ltr' n hn]) (fr.integrand Kt) (fr'.integrand Kt)
    (Kt.q : ℂ)⁻¹ (markBase m₁ m₂) (fun _ => 0) ?_
  intro κ ℓ hκ hℓ
  have hx' : κ st.nx < Kt.q := hκ.1 _ st.nx_mem
  have hy : κ st.ny < Kt.q := hκ.1 _ st.ny_mem
  -- the colours of the corners stay below `Kt.q` when those of `kz` and `kb` are set
  have range : ∀ z w : ℕ, z < Kt.q → w < Kt.q →
      ∀ k ∈ fr.corners, Function.update (Function.update κ st.kz z) st.kb w k < Kt.q := by
    intro z w hz hw k hk
    rcases List.mem_append.mp (st.corners_perm.subset hk) with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [Function.update_of_ne hzb, Function.update_self]
        exact hz
      · rw [Function.update_self]
        exact hw
    · rw [Function.update_of_ne (hgone k h).2, Function.update_of_ne (hgone k h).1]
      exact hκ.1 k h
  have vB : Valid Kt.dim W (st.b.map ℓ) :=
    valid_of_dims Kt.dim fr.ltr ℓ st.b W st.dims_b fun m hm => hℓ.1 m (st.b_others m hm)
  -- the other regions read the second sides of the stack
  set R : List ℕ → ℂ := fun δ => st.Rd κ (assign ℓ st.d.reverse δ) with hR
  have hRd : ∀ κ' ℓ' : ℕ → ℕ, (∀ m, m ∉ [st.kz, st.kb] → κ' m = κ m) →
      (∀ m, m ∉ st.a ++ (st.c ++ st.d) → ℓ' m = ℓ m) → st.Rd κ' ℓ' = R (st.d.map ℓ').reverse := by
    intro κ' ℓ' hκ' hℓ'
    simp only [hR]
    refine st.Rd_off κ' κ ℓ' _ hκ' fun m hm => ?_
    rw [← List.map_reverse]
    by_cases hmd : m ∈ st.d
    · rw [assign_map_self ℓ' ℓ st.d.reverse (List.nodup_reverse.mpr ndd) m (List.mem_reverse.mpr hmd)]
    · rw [assign_of_not_mem ℓ st.d.reverse _ (fun h => hmd (List.mem_reverse.mp h))]
      exact hℓ' m fun h => by
        rcases List.mem_append.mp h with h | h
        · exact hm (List.mem_append_left _ h)
        · rcases List.mem_append.mp h with h | h
          · exact hm (List.mem_append_right _ h)
          · exact hmd h
  -- the corner `kb` reads the root colour of `y`
  have hw : ∀ z : Fin Kt.q, ∑ w : Fin Kt.q, sumVars (fr.ldim Kt) (st.a ++ (st.c ++ st.d))
      (fr.integrand Kt (Function.update (Function.update κ st.kz z.val) st.kb w.val)) ℓ =
      sumVars (fr.ldim Kt) (st.a ++ (st.c ++ st.d))
        (fr.integrand Kt (Function.update (Function.update κ st.kz z.val) st.kb (κ st.ny))) ℓ := by
    intro z
    rw [Finset.sum_eq_single (⟨κ st.ny, hy⟩ : Fin Kt.q)]
    · intro w _ hw
      refine (sumVars_congr _ _ _ (fun _ => 0) _ fun ℓ₃ => ?_).trans (sumVars_zero _ _ _)
      simp only [Frame.integrand]
      rw [st.vert _ _ (range z.val w.val z.isLt w.isLt), Function.update_self,
        Function.update_of_ne (hgone _ st.ny_mem).2,
        Function.update_of_ne (hgone _ st.ny_mem).1, ite_eq_right fun e => hw (Fin.ext e.symm)]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the integrand at the colour `z` of the deleted `P`, on the three blocks of names
  have hz : ∀ z : Fin Kt.q, sumVars (fr.ldim Kt) (st.a ++ (st.c ++ st.d))
      (fr.integrand Kt (Function.update (Function.update κ st.kz z.val) st.kb (κ st.ny))) ℓ =
      sumOver Kt.dim (WordNode.dualWord V) (fun δ => sumOver Kt.dim W (fun α =>
        sumOver Kt.dim (WordNode.dualWord V) (fun γ =>
          (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W (κ st.nx) x.val α (st.b.map ℓ) *
            wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse *
              (st.Ψ x.val κ ℓ * st.Rh κ ℓ)) *
          (Matrix.trace (Qc Kt.H ⟨κ st.ny, hy⟩ * Pc ⟨κ st.nx, hx'⟩ * st.Y κ ℓ) *
            Matrix.trace (Pc z * Qc Kt.H ⟨κ st.ny, hy⟩ * st.X κ ℓ)) * (st.O γ α * R δ)))) := by
    intro z
    set κ₁ := Function.update (Function.update κ st.kz z.val) st.kb (κ st.ny) with hκ₁
    have k_ny : κ₁ st.ny = κ st.ny := by
      rw [hκ₁, Function.update_of_ne (hgone _ st.ny_mem).2, Function.update_of_ne (hgone _ st.ny_mem).1]
    have k_nx : κ₁ st.nx = κ st.nx := by
      rw [hκ₁, Function.update_of_ne (hgone _ st.nx_mem).2, Function.update_of_ne (hgone _ st.nx_mem).1]
    have k_kb : κ₁ st.kb = κ st.ny := by rw [hκ₁, Function.update_self]
    have k_kz : κ₁ st.kz = z.val := by rw [hκ₁, Function.update_of_ne hzb, Function.update_self]
    have k_off : ∀ m, m ∉ [st.kz, st.kb] → κ₁ m = κ m := fun m hm => by
      rw [hκ₁, Function.update_of_ne (fun e => hm (by simp [e])), Function.update_of_ne (fun e => hm (by simp [e]))]
    have r₁ : ∀ k ∈ fr.corners, κ₁ k < Kt.q := range z.val (κ st.ny) z.isLt hy
    rw [sumVars_perm _ hperm nacd, hld]
    refine (sumVars_congr_on _ _ _ _ ℓ fun ℓ₃ hv => ?_).trans (sumVars_three Kt.dim fr.ltr st.d st.a st.c ndac
      (WordNode.dualWord V) W (WordNode.dualWord V) dimsU_d st.dims_a dimsU_c (fun δ α γ =>
        (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W (κ st.nx) x.val α (st.b.map ℓ) *
          wordBlock Kt.q (Kt.pass false) V x.val z.val γ.reverse δ.reverse * (st.Ψ x.val κ ℓ * st.Rh κ ℓ)) *
        (Matrix.trace (Qc Kt.H ⟨κ st.ny, hy⟩ * Pc ⟨κ st.nx, hx'⟩ * st.Y κ ℓ) *
          Matrix.trace (Pc z * Qc Kt.H ⟨κ st.ny, hy⟩ * st.X κ ℓ)) * (st.O γ α * R δ)) ℓ)
    · have hℓ₃ : ∀ m, m ∉ st.a ++ (st.c ++ st.d) → ℓ₃ m = ℓ m := fun m hm =>
        hv.2 m fun h => hm (hperm.mem_iff.mpr h)
      have off := st.off κ₁ κ ℓ₃ ℓ k_off hℓ₃
      have hb : st.b.map ℓ₃ = st.b.map ℓ :=
        List.map_congr_left fun m hm => hℓ₃ m (oth m (st.b_others m hm))
      simp only [Frame.integrand]
      rw [mul_assoc _ (fr.regionProd ℓ₃), st.region, st.vert κ₁ ℓ₃ r₁, st.host, k_ny, k_nx, k_kb, k_kz, ite_eq_left rfl,
        one_mul, off.2.1, off.2.2.1, off.2.2.2, hb, hRd κ₁ ℓ₃ k_off hℓ₃, cornerAt_of_lt true hy,
        cornerAt_of_lt false hx', cornerAt_of_lt false z.isLt]
      simp only [off.1, corner, ↓reduceIte, Bool.false_eq_true, Fin.eta, List.reverse_reverse, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
  -- the right side, on the two blocks of names
  have hr : sumVars (fr.ldim Kt) st.a (fr'.integrand Kt κ) ℓ =
      sumOver Kt.dim W (fun α =>
        (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W (κ st.nx) x.val α (st.b.map ℓ) *
          (st.Ψ x.val κ ℓ * st.Rh κ ℓ)) *
        Matrix.trace (Qc Kt.H ⟨κ st.ny, hy⟩ * st.X κ ℓ * Pc ⟨κ st.nx, hx'⟩ * st.Y κ ℓ) *
        sumOver Kt.dim (WordNode.dualWord V) (fun δ => st.O δ α * R δ)) := by
    rw [hld]
    refine (sumVars_congr_on _ _ _ _ ℓ fun ℓ₁ hv₁ => ?_).trans (sumVars_block_rev Kt.dim fr.ltr st.a nda W
      st.dims_a (fun α =>
        (∑ x : Fin Kt.q, wordBlock Kt.q (Kt.pass false) W (κ st.nx) x.val α (st.b.map ℓ) *
          (st.Ψ x.val κ ℓ * st.Rh κ ℓ)) *
        Matrix.trace (Qc Kt.H ⟨κ st.ny, hy⟩ * st.X κ ℓ * Pc ⟨κ st.nx, hx'⟩ * st.Y κ ℓ) *
        sumOver Kt.dim (WordNode.dualWord V) (fun δ => st.O δ α * R δ)) ℓ)
    · have hℓ₁ : ∀ m, m ∉ st.a ++ (st.c ++ st.d) → ℓ₁ m = ℓ m := fun m hm =>
        hv₁.2 m fun h => hm (List.mem_append_left _ h)
      have off := st.off κ κ ℓ₁ ℓ (fun _ _ => rfl) hℓ₁
      have hb : st.b.map ℓ₁ = st.b.map ℓ :=
        List.map_congr_left fun m hm => hℓ₁ m (oth m (st.b_others m hm))
      -- the region of the face beyond the stem reads `a` through `O`
      have hreg : sumVars (fr.ldim Kt) st.d
          (fun ℓ₂ => st.O (st.d.map ℓ₂).reverse (st.a.map ℓ₂).reverse * st.Rd κ ℓ₂) ℓ₁ =
          sumOver Kt.dim (WordNode.dualWord V) (fun δ => st.O δ (st.a.map ℓ₁).reverse * R δ) := by
        rw [hld]
        refine (sumVars_congr_on _ _ _ _ ℓ₁ fun ℓ₂ hv₂ => ?_).trans (sumVars_block_rev Kt.dim fr.ltr st.d ndd
          (WordNode.dualWord V) dimsU_d (fun δ => st.O δ (st.a.map ℓ₁).reverse * R δ) ℓ₁)
        · have ha₂ : st.a.map ℓ₂ = st.a.map ℓ₁ :=
            List.map_congr_left fun m hm => hv₂.2 m fun h => adisj m hm (List.mem_append_right _ h)
          have hℓ₂ : ∀ m, m ∉ st.a ++ (st.c ++ st.d) → ℓ₂ m = ℓ m := fun m hm => by
            rw [hv₂.2 m fun h => hm (List.mem_append_right _ (List.mem_append_right _ h))]
            exact hℓ₁ m hm
          rw [ha₂, hRd κ ℓ₂ (fun _ _ => rfl) hℓ₂]
      simp only [Frame.integrand]
      rw [mul_assoc _ (fr'.regionProd ℓ₁), st.region', hreg, st.vert', st.host', off.2.1, off.2.2.1, off.2.2.2, hb,
        cornerAt_of_lt true hy, cornerAt_of_lt false hx']
      simp only [off.1, corner, ↓reduceIte, Bool.false_eq_true, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
  -- the identity
  simp only [sumVars]
  rw [Finset.sum_congr rfl fun z _ => hw z, Finset.sum_congr rfl fun z _ => hz z, hr]
  exact bigonMerge_core hH ML W V old mateV st.O nat (κ st.nx) (κ st.ny) hx' hy (st.b.map ℓ) vB
    (fun x => st.Ψ x κ ℓ * st.Rh κ ℓ) R (st.X κ ℓ) (st.Y κ ℓ)

end BigonMergeStep

end SymPlGH.Decision.Even.Open
