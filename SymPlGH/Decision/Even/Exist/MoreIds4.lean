module

public import SymPlGH.Decision.Even.Exist.MoreIds3
public import SymPlGH.Decision.Even.CertCpnMore

/-!
# The identities of the coupons from their laws

Theorem 42.1, test 1, and Section 42, read in the converse direction: the naturality
identities of a map from its naturality (`natMapIds_of_laws`), the normal-form identity of a coupon from its
normal form (`nfDecIds_of_laws`), the junction identities from the junction values (`jnIds_of_laws`) and the
vertex identities from the vertex values (`vnIds_of_laws`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ} {q : ℕ} {u : ℕ → ℕ}

/-- The entries of a word block times a map, as a sum over assignments. -/
theorem wbF_map_entry (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (Y : Word) {J : FM} {j i : ℕ} (hj : j < q) (hi : i < q)
    {y' : List ℕ} (hy' : Valid dim Y y') {n c : ℕ} (hc : c < n) :
    fmul (dimsOf dim Y).prod (dimsOf dim Y).prod n (wbF q mat (lettersOf dim slotOf Y) j i) J
        (flatOf (dimsOf dim Y) y') c =
      sumOver dim Y (fun y => wordBlock q (hbOf (q := q) dim slotOf mat) Y j i y' y * J (flatOf (dimsOf dim Y) y) c) := by
  have hfy := flatOf_lt (valid_forall₂ hy')
  rw [SymPlGH.Record.Direct.sumOver_congr dim (g := fun y => wbF q mat (lettersOf dim slotOf Y) j i
      (flatOf (dimsOf dim Y) y') (flatOf (dimsOf dim Y) y) * J (flatOf (dimsOf dim Y) y) c) Y (fun y hy => by
        rw [wb_entry dim slotOf Y y' y hy' hy j i hj hi]),
    sumOver_eq_flat dim (fun z => wbF q mat (lettersOf dim slotOf Y) j i (flatOf (dimsOf dim Y) y') z * J z c) Y]
  simp [fmul, hfy, hc]

/-- The entries of a map times a word block, as a sum over assignments. -/
theorem map_wbF_entry (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (X : Word) {J : FM} {j i : ℕ} (hj : j < q) (hi : i < q)
    {x : List ℕ} (hx : Valid dim X x) {m r : ℕ} (hr : r < m) :
    fmul m (dimsOf dim X).prod (dimsOf dim X).prod J (wbF q mat (lettersOf dim slotOf X) j i) r
        (flatOf (dimsOf dim X) x) =
      sumOver dim X (fun x' => J r (flatOf (dimsOf dim X) x') * wordBlock q (hbOf (q := q) dim slotOf mat) X j i x' x) := by
  have hfx := flatOf_lt (valid_forall₂ hx)
  rw [SymPlGH.Record.Direct.sumOver_congr dim (g := fun x' => J r (flatOf (dimsOf dim X) x') *
      wbF q mat (lettersOf dim slotOf X) j i (flatOf (dimsOf dim X) x') (flatOf (dimsOf dim X) x)) X
      (fun x' hx' => by rw [wb_entry dim slotOf X x' x hx' hx j i hj hi]),
    sumOver_eq_flat dim (fun z => J r z * wbF q mat (lettersOf dim slotOf X) j i z (flatOf (dimsOf dim X) x)) X]
  simp [fmul, hfx, hr]

/-- **The naturality identities of a map from its naturality.** -/
theorem natMapIds_of_laws (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (X Y : Word)
    (hlX : ∀ x ∈ X, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1)
    (hlY : ∀ x ∈ Y, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) {J : ℕ}
    (hJ : rows J = (dimsOf dim Y).prod ∧ cols J = (dimsOf dim X).prod)
    (hn : IsNaturalMap dim q (hbOf (q := q) dim slotOf mat) X Y
      (fun y x => mat J (flatOf (dimsOf dim Y) y) (flatOf (dimsOf dim X) x))) :
    ∀ e ∈ natMapIds q u (lettersOf dim slotOf Y) (lettersOf dim slotOf X) J, PairAt mat rows cols e := by
  have eJ : Ev (fOps mat) rows cols (slotTok J) ((dimsOf dim Y).prod, (dimsOf dim X).prod, mat J) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) J
    rwa [hJ.1, hJ.2] at this
  intro e he
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hj hi
  have evY := ev_wbT hq hu (lettersOf dim slotOf Y) (sizes_lettersOf dim slotOf hlY) j i hj hi
  have evX := ev_wbT hq hu (lettersOf dim slotOf X) (sizes_lettersOf dim slotOf hlX) j i hj hi
  rw [lettersOf_dims] at evY evX
  have m1 := Ev.mul evY eJ rfl
  have m2 := Ev.mul eJ evX rfl
  refine pairAt_of_ev m1 m2 fun r hr c hc => ?_
  obtain ⟨y', hy', rfl⟩ := exists_valid_flatOf dim Y r hr
  obtain ⟨x, hx, rfl⟩ := exists_valid_flatOf dim X c hc
  show fmul _ _ _ _ _ _ _ = fmul _ _ _ _ _ _ _
  rw [wbF_map_entry dim slotOf Y hj hi hy' hc, map_wbF_entry dim slotOf X hj hi hx hr]
  exact hn i j hi hj y' x hy' hx

/-- **The normal-form identity of a coupon from its normal form.** -/
theorem nfDecIds_of_laws (dim : ℕ → ℕ) {S d : ℕ} {terms : List NFTerm} (hne : terms ≠ []) (hS : rows S = d ∧ cols S = 1)
    (hJ : ∀ t ∈ terms, rows t.1 = d ∧ cols t.1 = (dimsOf dim (termWord t)).prod)
    (hv : ∀ t ∈ terms, (∀ b, t.2.1 = some b → rows b.2 = dim b.1.1 ∧ cols b.2 = 1) ∧
      (∀ b, t.2.2 = some b → rows b.2 = dim b.1.1 ∧ cols b.2 = 1))
    (hdec : ∀ a < d, mat S a 0 = (terms.map fun t => ∑ c ∈ range (vacDim dim t.2.1 * vacDim dim t.2.2),
      mat t.1 a c * fkron (vacDim dim t.2.1) 1 (vacDim dim t.2.2) 1 (vacM mat t.2.1) (vacM mat t.2.2) c 0).sum) :
    ∀ e ∈ nfDecIds S terms, PairAt mat rows cols e := by
  have eS : Ev (fOps mat) rows cols (slotTok S) (d, 1, mat S) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) S
    rwa [hS.1, hS.2] at this
  have eT : ∀ t ∈ terms, Ev (fOps mat) rows cols (termToks t) (d, 1, fmul d (vacDim dim t.2.1 * vacDim dim t.2.2) 1
      (mat t.1) (fkron (vacDim dim t.2.1) 1 (vacDim dim t.2.2) 1 (vacM mat t.2.1) (vacM mat t.2.2))) := by
    intro t ht
    have eJ : Ev (fOps mat) rows cols (slotTok t.1) (d, vacDim dim t.2.1 * vacDim dim t.2.2, mat t.1) := by
      have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) t.1
      rwa [(hJ t ht).1, (hJ t ht).2, termWord_dims] at this
    have eK := Ev.kron (ev_vacToks (mat := mat) dim (hv t ht).1) (ev_vacToks (mat := mat) dim (hv t ht).2)
    exact (Ev.mul eJ eK rfl).congr rfl
  have eSum := ev_sumToksL (fun _ _ _ _ => rfl) (fun t => boxed_fmul _ _ _ _ _) terms hne eT
  intro e he
  rw [nfDecIds, List.mem_singleton] at he
  subst he
  refine pairAt_of_ev eS eSum fun a ha c hc => ?_
  obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
  rw [hdec a ha, list_sum_apply]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp [fmul, ha]

/-- **The junction identities from the junction values.** -/
theorem jnIds_of_laws {dj dT d1 dp VTj V1 Vp S : ℕ} {wj wS w1 wp : ℕ → ℕ} {tri : List (ℕ × ℕ × ℕ)} (hdj : 0 < dj)
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hwj : ∀ a < dj, rows (wj a) = dj ∧ cols (wj a) = 1 ∧ mat (wj a) = unitCol dj a)
    (hwS : ∀ a < dj * dT, rows (wS a) = dj * dT ∧ cols (wS a) = 1 ∧ mat (wS a) = unitCol (dj * dT) a)
    (hw1 : ∀ a < d1, rows (w1 a) = d1 ∧ cols (w1 a) = 1 ∧ mat (w1 a) = unitCol d1 a)
    (hwp : ∀ a < dp, rows (wp a) = dp ∧ cols (wp a) = 1 ∧ mat (wp a) = unitCol dp a)
    (hVTj : rows VTj = q ∧ cols VTj = dj) (hV1 : rows V1 = d1 ∧ cols V1 = q) (hVp : rows Vp = dp ∧ cols Vp = q)
    (hS : rows S = dj * dT ∧ cols S = 1) (htri : ∀ e ∈ tri, e.1 < dT ∧ e.2.1 < d1 ∧ e.2.2 < dp)
    (hjn : ∀ x < q, ∀ e ∈ tri,
      ((List.range dj).map fun c => mat VTj x c * mat S (c * dT + e.1) 0).sum = mat V1 e.2.1 x * mat Vp e.2.2 x) :
    ∀ e ∈ jnIds q u dj dT VTj V1 Vp S wj wS w1 wp tri, PairAt mat rows cols e := by
  intro e' he'
  obtain ⟨x, hx, he'⟩ := List.mem_flatMap.1 he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  rw [List.mem_range] at hx
  obtain ⟨hτ, h1, hp⟩ := htri e he
  have hidx : ∀ c < dj, c * dT + e.1 < dj * dT := fun c hc => by nlinarith
  obtain ⟨F, eF, vF⟩ := ev_prodSumToks (mat := mat) (rows := rows) (cols := cols)
    (l := List.range dj) (by simp; omega)
    (P := fun c => entUV u wj (slotTok VTj) x c) (Q := fun c => rowToks (wS (c * dT + e.1)) S)
    (a := fun c => mat VTj x c) (b := fun c => mat S (c * dT + e.1) 0)
    (fun c hc => ev_entry (hu x hx) (hwj c (List.mem_range.1 hc)) hVTj hx (List.mem_range.1 hc))
    (fun c hc => ev_colEntry (hwS _ (hidx c (List.mem_range.1 hc))) hS (hidx c (List.mem_range.1 hc)))
  obtain ⟨A, eA, vA⟩ := ev_entry (hw1 _ h1) (hu x hx) hV1 h1 hx
  obtain ⟨B, eB, vB⟩ := ev_entry (hwp _ hp) (hu x hx) hVp hp hx
  refine pairAt_of_ev eF (Ev.mul eA eB rfl) fun r hr c hc => ?_
  obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
  obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
  show F 0 0 = fmul 1 1 1 A B 0 0
  rw [vF, fmul11, vA, vB, hjn x hx e he]

/-- **The vertex identities from the vertex values.** -/
theorem vnIds_of_laws {S D C Zs G Vg g dS dZ dg : ℕ} {wS wZ wg : ℕ → ℕ} {fld : ℕ → Option ℕ}
    {pairs : List (ℕ × List (ℕ × ℕ))}
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hwS : ∀ a < dS, rows (wS a) = dS ∧ cols (wS a) = 1 ∧ mat (wS a) = unitCol dS a)
    (hwZ : ∀ a < dZ, rows (wZ a) = dZ ∧ cols (wZ a) = 1 ∧ mat (wZ a) = unitCol dZ a)
    (hwg : ∀ a < dg, rows (wg a) = dg ∧ cols (wg a) = 1 ∧ mat (wg a) = unitCol dg a)
    (hS : rows S = dS ∧ cols S = 1) (hD : rows D = q ∧ cols D = dZ) (hC : rows C = 1 ∧ cols C = 1)
    (hZ : rows Zs = 1 ∧ cols Zs = 1) (hG : rows G = q ∧ cols G = 1) (hVg : rows Vg = dg ∧ cols Vg = q)
    (hpairs : ∀ p ∈ pairs, p.2 ≠ [] ∧ p.1 < dg ∧ ∀ z ∈ p.2, z.1 < dS ∧ z.2 < dZ)
    (hvn : ∀ a < q, ∀ p ∈ pairs, (p.2.map fun z => mat S z.1 0 * mat D a z.2).sum =
      (fld a).elim 0 fun e => mat C 0 0 * (mat Zs 0 0 ^ e * (mat G a 0 ^ g * mat Vg p.1 a))) :
    ∀ e ∈ vnIds q u S D C Zs G Vg g wS wZ wg fld pairs, PairAt mat rows cols e := by
  have sl : ∀ {k r c : ℕ}, rows k = r ∧ cols k = c → Ev (fOps mat) rows cols (slotTok k) (r, c, mat k) := by
    intro k r c hk
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) k
    rwa [hk.1, hk.2] at this
  intro e he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at ha
  obtain ⟨hne, hft, hz⟩ := hpairs p hp
  obtain ⟨F, eF, vF⟩ := ev_prodSumToks (mat := mat) (rows := rows) (cols := cols) (l := p.2) hne
    (P := fun z => rowToks (wS z.1) S) (Q := fun z => entUV u wZ (slotTok D) a z.2)
    (a := fun z => mat S z.1 0) (b := fun z => mat D a z.2)
    (fun z hz' => ev_colEntry (hwS _ (hz z hz').1) hS (hz z hz').1)
    (fun z hz' => ev_entry (hu a ha) (hwZ _ (hz z hz').2) hD ha (hz z hz').2)
  have hv := hvn a ha p hp
  rw [← vF] at hv
  unfold vnRhs
  rcases hf : fld a with _ | e
  · rw [hf] at hv
    refine pairAt_of_ev eF (ev_zeroToks 1) fun r hr c hc => ?_
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    rw [hv]
    rfl
  · rw [hf] at hv
    obtain ⟨Z1, eZ1, -, vZ1⟩ := ev_powT (sl hZ) e
    obtain ⟨G1, eG1, -, vG1⟩ := ev_powT (ev_rowToks (hu a ha) hG) g
    obtain ⟨V1, eV1, vV1⟩ := ev_entry (hwg _ hft) (hu a ha) hVg hft ha
    refine pairAt_of_ev eF (Ev.mul (sl hC) (Ev.mul eZ1 (Ev.mul eG1 eV1 rfl) rfl) rfl) fun r hr c hc => ?_
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    show F 0 0 = fmul 1 1 1 (mat C) (fmul 1 1 1 Z1 (fmul 1 1 1 G1 V1)) 0 0
    rw [hv, fmul11, fmul11, fmul11, vZ1, vG1, vV1, row_entry ha (mat G) 0 zero_lt_one]
    rfl

end SymPlGH.Decision.Even.Exist
