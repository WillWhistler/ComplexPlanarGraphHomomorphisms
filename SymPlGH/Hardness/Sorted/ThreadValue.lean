module

public import SymPlGH.Hardness.Sorted.PumpClasses

/-!
# Thread: the value of the threaded network

Theorem 29.2, on the incidence data of the threaded map.
Only the vertex functions of the column parts enter the value: a part is
a column vertex of the threaded map (a trunk, or an empty part with four
`K`-edges), and its vertex function, after the `U`-factors are removed, is

`∑_{c ∈ C_j} w_p(c) ∏_{edges e of p} V_j(i_e, c)^{(s_e)}`

(`partVal`; `z^{(+)} = z`, `z^{(-)} = conj z`; `C_j` the column class of
the part, shared through the column ties). A network is a list of parts
and its value `netVal` the product of their vertex functions.

* `Step N N' f t ρ ρ'`: one stage (Lemma 29.3) on the parts. At a trunk
  (`Step.trunk`) the trunk loses the `K`-edges `f, t` and receives
  `B' = (ρ', s_f)` and `B = (ρ, s_t)`, and the new empty part `c^L` has
  the matched pairs `{t, A}` and `{A', f}`, `A = (ρ, -s_t)`,
  `A' = (ρ', -s_f)`. At an empty part (`Step.empty`) the stage is at one of
  its matched pairs `(f, t)`; the part left keeps the
  other matched pair and receives `{B', B}`, and the new part is frozen
  (never re-split) and compares both `{t, A} ~ {A', f}` and
  `{f, t} ~ {A, A'}`.
* `netVal_step_copy`, `netVal_step_anti`: **one stage multiplies the value
  by `n`** at a copy (`i_ρ = i_t`, `i_ρ' = i_f`) and at an antipodal copy
  (`i_ρ = S i_t`, `i_ρ' = S i_f`) (Lemma 29.3).
* `Conn`: the comparisons of matched pairs; `conn_step` (comparisons
  survive every later stage: "that re-split places a pair `θ` between `P1`
  and `θ_s` in the same way"); `cubeT_eq_of_conn` (**the chains**: a
  nonzero value forces equal `R̃` values along every comparison, by the
  ratio pairing).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Sorted.Thread

open Finset SymPlGH.Hardness.Sorted.Channel
open scoped ComplexConjugate BigOperators

/-- A `K`-edge seen from its column part: the row and the sign (`true` for
`+`). -/
abbrev Edge := ℕ × Bool

/-- A column part of the threaded map. `trunk col fld es`: the trunk of the
column `col` of `G`, with its field `fld` and its `K`-edges. `empty col fz
e₁ e₂ e₃ e₄`: an empty part with the matched pairs `{e₁, e₂}` and
`{e₃, e₄}`; `fz` marks a part that is never re-split. -/
inductive Part (ι κ : Type) where
  | trunk (col : κ) (fld : ι → ℂ) (es : List Edge)
  | empty (col : κ) (fz : Bool) (e₁ e₂ e₃ e₄ : Edge)

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ}

/-- `z^{(s)}`. -/
def sgn (s : Bool) (z : ℂ) : ℂ := if s then z else conj z

/-- For a unimodular `z`, the two signed versions of `z` multiply to one. -/
theorem sgn_mul_sgn_not (s : Bool) {z : ℂ} (hz : conj z * z = 1) : sgn s z * sgn (!s) z = 1 := by
  cases s
  · simpa [sgn] using hz
  · simp only [sgn, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    rw [mul_comm]; exact hz

variable (R : RatioCube lab ρ K)

/-- The columns of a class. -/
def cols (j : R.J) : Finset ι := univ.filter fun c => R.cls c = j

/-- The factor of one edge at the column `c`. -/
def ev (ℓ : ℕ → Lab k e) (j : R.J) (c : ι) (x : Edge) : ℂ := sgn x.2 (R.V j (ℓ x.1) c)

/-- **The vertex function of a part** (for Lemma 29.3, with the `U`-factors
removed). -/
def partVal (ℓ : ℕ → Lab k e) (cl : κ → R.J) : Part ι κ → ℂ
  | .trunk col fld es => ∑ c ∈ cols R (cl col), fld c * (es.map (ev R ℓ (cl col) c)).prod
  | .empty col _ e₁ e₂ e₃ e₄ => ∑ c ∈ cols R (cl col),
      ev R ℓ (cl col) c e₁ * ev R ℓ (cl col) c e₂ * ev R ℓ (cl col) c e₃ * ev R ℓ (cl col) c e₄

/-- The value of a network: the product of its vertex functions. -/
def netVal (ℓ : ℕ → Lab k e) (cl : κ → R.J) (N : List (Part ι κ)) : ℂ :=
  (N.map (partVal R ℓ cl)).prod

/-- The network value is invariant under permuting the parts. -/
theorem netVal_perm (ℓ : ℕ → Lab k e) (cl : κ → R.J) {N N' : List (Part ι κ)} (h : N.Perm N') :
    netVal R ℓ cl N = netVal R ℓ cl N' :=
  (h.map _).prod_eq

/-- The network value of `p :: N` is the value of `p` times that of `N`. -/
theorem netVal_cons (ℓ : ℕ → Lab k e) (cl : κ → R.J) (p : Part ι κ) (N : List (Part ι κ)) :
    netVal R ℓ cl (p :: N) = partVal R ℓ cl p * netVal R ℓ cl N := by
  simp [netVal]

/-- The four ways an empty part can carry the matched pair `(f, t)`, the
other matched pair being `(o₁, o₂)`. -/
def HasPair (p : Part ι κ) (o₁ o₂ f t : Edge) : Prop :=
  ∃ col, p = .empty col false o₁ o₂ f t ∨ p = .empty col false o₁ o₂ t f ∨
    p = .empty col false f t o₁ o₂ ∨ p = .empty col false t f o₁ o₂

/-- One stage on the parts (Lemma 29.3). -/
inductive Step : List (Part ι κ) → List (Part ι κ) → Edge → Edge → ℕ → ℕ → Prop
  | trunk {N rest : List (Part ι κ)} {col : κ} {fld : ι → ℂ} {es : List Edge} {f t : Edge}
      {r r' : ℕ} (hN : N.Perm (.trunk col fld es :: rest)) (hf : f ∈ es) (ht : t ∈ es.erase f) :
      Step N (.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)]) ::
        .empty col false t (r, !t.2) (r', !f.2) f :: rest) f t r r'
  | empty {N rest : List (Part ι κ)} {p : Part ι κ} {col : κ} {o₁ o₂ f t : Edge} {r r' : ℕ}
      (hN : N.Perm (p :: rest)) (hp : HasPair p o₁ o₂ f t) (hcol : ∃ fz e₁ e₂ e₃ e₄,
        p = .empty col fz e₁ e₂ e₃ e₄) :
      Step N (.empty col false o₁ o₂ (r', f.2) (r, t.2) ::
        .empty col true t (r, !t.2) (r', !f.2) f :: rest) f t r r'

/-! ### One stage multiplies the value by `n` -/

/-- Signing is multiplicative. -/
theorem sgn_mul (b : Bool) (x y : ℂ) : sgn b (x * y) = sgn b x * sgn b y := by
  cases b <;> simp [sgn]

/-- Signing a sign leaves it unchanged. -/
theorem sgn_sign (b : Bool) {s : ℂ} (hs : s = 1 ∨ s = -1) : sgn b s = s := by
  rcases hs with h | h <;> cases b <;> simp [sgn, h]

/-- A relabelling `σ` of row labels acting on the ratio table of every
class by a unimodular phase `ε` and a sign `s` (the identity for a copy,
the antipode for an antipodal copy). -/
structure Twist (σ : Lab k e → Lab k e) where
  ε : R.J → Lab k e → ℂ
  s : R.J → ι → ℂ
  ε_unit : ∀ j i, conj (ε j i) * ε j i = 1
  s_sign : ∀ j c, R.cls c = j → s j c = 1 ∨ s j c = -1
  act : ∀ j i c, R.cls c = j → R.V j (σ i) c = ε j i * s j c * R.V j i c

/-- The copy: `σ = id`. -/
def Twist.copy : Twist R id where
  ε _ _ := 1
  s _ _ := 1
  ε_unit _ _ := by simp
  s_sign _ _ _ := Or.inl rfl
  act _ _ _ _ := by simp

/-- The antipodal copy: `σ = S` (Section 28). -/
theorem Twist.exists_anti (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) : Nonempty (Twist R anti) := by
  choose ε hε s hs hV using fun j => R.antipode hρ j
  exact ⟨⟨ε, s, hε, hs, hV⟩⟩

/-- Every entry of the ratio factor has unit modulus. -/
theorem V_unit (j : R.J) (i : Lab k e) (c : ι) :
    conj (R.V j i c) * R.V j i c = 1 := by
  obtain ⟨Λ, D⟩ := R.data j
  exact D.unit i c

/-- Each column class has `k 2 ^ e` columns. -/
theorem card_cols (j : R.J) : (cols R j).card = k * 2 ^ e := by
  obtain ⟨Λ, D⟩ := R.data j
  exact D.card

variable {R}

/-- Under a twist, each edge value transforms by the twist sign. -/
theorem ev_twist {σ : Lab k e → Lab k e} (T : Twist R σ) (ℓ : ℕ → Lab k e) (j : R.J) {c : ι}
    (hc : c ∈ cols R j) {x : Edge} {r : ℕ} (hr : ℓ r = σ (ℓ x.1)) (b : Bool) :
    ev R ℓ j c (r, b) = sgn b (T.ε j (ℓ x.1)) * T.s j c * ev R ℓ j c (x.1, b) := by
  have hcj : R.cls c = j := by simpa [cols] using hc
  simp only [ev, hr, T.act j _ c hcj, sgn_mul, sgn_sign b (T.s_sign j c hcj)]

/-- **One stage at a twisted copy multiplies the value by `n`**
(Lemma 29.3: `Z_m = n Z_(m-1)` at every copy and at every antipodal
copy). -/
theorem netVal_step {σ : Lab k e → Lab k e} (T : Twist R σ) (ℓ : ℕ → Lab k e) (cl : κ → R.J)
    {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (hstep : Step N N' f t r r')
    (hr : ℓ r = σ (ℓ t.1)) (hr' : ℓ r' = σ (ℓ f.1)) :
    netVal R ℓ cl N' = (k * 2 ^ e : ℕ) * netVal R ℓ cl N := by
  -- the phases of the two new rows
  have key : ∀ (j : R.J) (c : ι), c ∈ cols R j →
      ev R ℓ j c (r', f.2) * ev R ℓ j c (r, t.2) =
        (sgn f.2 (T.ε j (ℓ f.1)) * sgn t.2 (T.ε j (ℓ t.1))) *
          (ev R ℓ j c f * ev R ℓ j c t) := by
    intro j c hc
    rw [ev_twist T ℓ j hc hr' f.2, ev_twist T ℓ j hc hr t.2]
    have hs : T.s j c * T.s j c = 1 := by
      rcases T.s_sign j c (by simpa [cols] using hc) with h | h <;> rw [h] <;> norm_num
    have hf : (f.1, f.2) = f := rfl
    have ht : (t.1, t.2) = t := rfl
    rw [hf, ht]
    linear_combination (sgn f.2 (T.ε j (ℓ f.1)) * sgn t.2 (T.ε j (ℓ t.1)) *
      (ev R ℓ j c f * ev R ℓ j c t)) * hs
  have keyL : ∀ (j : R.J) (c : ι), c ∈ cols R j →
      ev R ℓ j c t * ev R ℓ j c (r, !t.2) * ev R ℓ j c (r', !f.2) * ev R ℓ j c f =
        sgn (!t.2) (T.ε j (ℓ t.1)) * sgn (!f.2) (T.ε j (ℓ f.1)) := by
    intro j c hc
    rw [ev_twist T ℓ j hc hr (!t.2), ev_twist T ℓ j hc hr' (!f.2)]
    have hs : T.s j c * T.s j c = 1 := by
      rcases T.s_sign j c (by simpa [cols] using hc) with h | h <;> rw [h] <;> norm_num
    have h1 := sgn_mul_sgn_not t.2 (V_unit R j (ℓ t.1) c)
    have h2 := sgn_mul_sgn_not f.2 (V_unit R j (ℓ f.1) c)
    simp only [ev] at h1 h2 ⊢
    linear_combination (sgn (!t.2) (T.ε j (ℓ t.1)) * sgn (!f.2) (T.ε j (ℓ f.1)) *
      (T.s j c * T.s j c) * sgn f.2 (R.V j (ℓ f.1) c) * sgn (!f.2) (R.V j (ℓ f.1) c)) * h1 +
      (sgn (!t.2) (T.ε j (ℓ t.1)) * sgn (!f.2) (T.ε j (ℓ f.1)) * (T.s j c * T.s j c)) * h2 +
      (sgn (!t.2) (T.ε j (ℓ t.1)) * sgn (!f.2) (T.ε j (ℓ f.1))) * hs
  have phase : ∀ j : R.J, (sgn f.2 (T.ε j (ℓ f.1)) * sgn t.2 (T.ε j (ℓ t.1))) *
      (sgn (!t.2) (T.ε j (ℓ t.1)) * sgn (!f.2) (T.ε j (ℓ f.1))) = 1 := by
    intro j
    have h1 := sgn_mul_sgn_not t.2 (T.ε_unit j (ℓ t.1))
    have h2 := sgn_mul_sgn_not f.2 (T.ε_unit j (ℓ f.1))
    linear_combination (sgn f.2 (T.ε j (ℓ f.1)) * sgn (!f.2) (T.ε j (ℓ f.1))) * h1 + h2
  have newPart : ∀ col fz, partVal R ℓ cl (.empty col fz t (r, !t.2) (r', !f.2) f) =
      (k * 2 ^ e : ℕ) * (sgn (!t.2) (T.ε (cl col) (ℓ t.1)) * sgn (!f.2) (T.ε (cl col) (ℓ f.1))) := by
    intro col fz
    simp only [partVal]
    rw [Finset.sum_congr rfl fun c hc => keyL (cl col) c hc, Finset.sum_const, card_cols,
      nsmul_eq_mul]
  cases hstep with
  | trunk hN hf ht =>
    rename_i rest col fld es
    rw [netVal_perm R ℓ cl hN, netVal_cons, netVal_cons, netVal_cons, newPart]
    have hold : partVal R ℓ cl (.trunk col fld ((es.erase f).erase t ++ [(r', f.2), (r, t.2)])) =
        (sgn f.2 (T.ε (cl col) (ℓ f.1)) * sgn t.2 (T.ε (cl col) (ℓ t.1))) *
          partVal R ℓ cl (.trunk col fld es) := by
      simp only [partVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hp : es.Perm (f :: t :: (es.erase f).erase t) :=
        (List.perm_cons_erase hf).trans (List.Perm.cons f (List.perm_cons_erase ht))
      rw [(hp.map (ev R ℓ (cl col) c)).prod_eq]
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      have := key (cl col) c hc
      linear_combination (fld c * ((List.map (ev R ℓ (cl col) c) ((es.erase f).erase t)).prod)) * this
    rw [hold]
    have := phase (cl col)
    linear_combination ((k * 2 ^ e : ℕ) * partVal R ℓ cl (.trunk col fld es) *
      netVal R ℓ cl rest) * this
  | empty hN hp hcol =>
    rename_i rest p col o₁ o₂
    rw [netVal_perm R ℓ cl hN, netVal_cons, netVal_cons, netVal_cons, newPart]
    obtain ⟨fz, e₁, e₂, e₃, e₄, rfl⟩ := hcol
    have hval : partVal R ℓ cl (.empty col fz e₁ e₂ e₃ e₄) = ∑ c ∈ cols R (cl col),
        ev R ℓ (cl col) c o₁ * ev R ℓ (cl col) c o₂ * ev R ℓ (cl col) c f * ev R ℓ (cl col) c t := by
      obtain ⟨col', h | h | h | h⟩ := hp <;> cases h <;> simp only [partVal] <;>
        refine Finset.sum_congr rfl fun c _ => by ring
    have hold : partVal R ℓ cl (.empty col false o₁ o₂ (r', f.2) (r, t.2)) =
        (sgn f.2 (T.ε (cl col) (ℓ f.1)) * sgn t.2 (T.ε (cl col) (ℓ t.1))) *
          partVal R ℓ cl (.empty col fz e₁ e₂ e₃ e₄) := by
      rw [hval]
      simp only [partVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have := key (cl col) c hc
      linear_combination (ev R ℓ (cl col) c o₁ * ev R ℓ (cl col) c o₂) * this
    rw [hold]
    have := phase (cl col)
    linear_combination ((k * 2 ^ e : ℕ) * partVal R ℓ cl (.empty col fz e₁ e₂ e₃ e₄) *
      netVal R ℓ cl rest) * this

/-! ### Comparisons and chains -/

/-- The comparisons carried by one part: the two matched pairs of an empty
part (each of two `K`-edges of opposite signs), and for a frozen part also
the second pairing `{e₁, e₄} ~ {e₂, e₃}` (for Lemma 29.3). Pairs are
recorded by their rows. -/
def Comp : Part ι κ → ℕ × ℕ → ℕ × ℕ → Prop
  | .trunk .., _, _ => False
  | .empty _ fz e₁ e₂ e₃ e₄, P, Q =>
      (e₁.2 ≠ e₂.2 ∧ e₃.2 ≠ e₄.2 ∧ P = (e₁.1, e₂.1) ∧ Q = (e₃.1, e₄.1)) ∨
      (fz = true ∧ e₁.2 ≠ e₄.2 ∧ e₂.2 ≠ e₃.2 ∧ P = (e₁.1, e₄.1) ∧ Q = (e₂.1, e₃.1))

/-- The equivalence of row pairs generated by the comparisons of a network
(and by exchanging the two rows of a pair). -/
def Conn (N : List (Part ι κ)) : ℕ × ℕ → ℕ × ℕ → Prop :=
  Relation.EqvGen fun P Q => (∃ p ∈ N, Comp p P Q) ∨ Q = P.swap

/-- Components of a part are connected in the network. -/
theorem conn_gen {N : List (Part ι κ)} {p : Part ι κ} (hp : p ∈ N) {P Q : ℕ × ℕ} (h : Comp p P Q) :
    Conn N P Q := Relation.EqvGen.rel _ _ (Or.inl ⟨p, hp, h⟩)

/-- Every position pair is connected to its swap. -/
theorem conn_swap (N : List (Part ι κ)) (P : ℕ × ℕ) : Conn N P P.swap :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- Connection of part positions is symmetric. -/
theorem Conn.symm {N : List (Part ι κ)} {P Q : ℕ × ℕ} (h : Conn N P Q) : Conn N Q P :=
  Relation.EqvGen.symm _ _ h

/-- Connection of part positions is transitive. -/
theorem Conn.trans {N : List (Part ι κ)} {P Q S : ℕ × ℕ} (h : Conn N P Q) (h' : Conn N Q S) :
    Conn N P S :=
  Relation.EqvGen.trans _ _ _ h h'

/-- In the network whose first two parts are the two empty parts of a resplit at rows `r, r'`, the
    position pair `(o₁, o₂)` is connected both to `(f, t)` and to `(t, f)`. -/
theorem conn_resplit {rest : List (Part ι κ)} {col : κ} {o₁ o₂ f t : Edge} {r r' : ℕ}
    (ho : o₁.2 ≠ o₂.2) (hft : f.2 ≠ t.2) :
    Conn (.empty col false o₁ o₂ (r', f.2) (r, t.2) ::
        .empty col true t (r, !t.2) (r', !f.2) f :: rest) (o₁.1, o₂.1) (f.1, t.1) ∧
      Conn (.empty col false o₁ o₂ (r', f.2) (r, t.2) ::
        .empty col true t (r, !t.2) (r', !f.2) f :: rest) (o₁.1, o₂.1) (t.1, f.1) := by
  have a1 := conn_gen (N := .empty col false o₁ o₂ (r', f.2) (r, t.2) ::
        .empty col true t (r, !t.2) (r', !f.2) f :: rest) List.mem_cons_self
    (P := (o₁.1, o₂.1)) (Q := (r', r)) (Or.inl ⟨ho, hft, rfl, rfl⟩)
  have a2 := conn_gen (N := .empty col false o₁ o₂ (r', f.2) (r, t.2) ::
        .empty col true t (r, !t.2) (r', !f.2) f :: rest)
    (List.mem_cons_of_mem _ List.mem_cons_self) (P := (t.1, f.1)) (Q := (r, r'))
    (Or.inr ⟨rfl, Ne.symm hft, by simpa using Ne.symm hft, rfl, rfl⟩)
  have a3 := (a1.trans (conn_swap _ (r', r))).trans a2.symm
  exact ⟨a3.trans (conn_swap _ (t.1, f.1)), a3⟩

/-- **Comparisons survive every stage** (for Lemma 29.3: a re-split
at a matched pair `P2` of a part comparing `P1` with `P2` places the pair
`θ` of the two thread rows between them). -/
theorem conn_step {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (hs : Step N N' f t r r')
    {P Q : ℕ × ℕ} (h : Conn N P Q) : Conn N' P Q := by
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with ⟨p, hp, hc⟩ | hsw
    · cases hs with
      | trunk hN hf ht =>
        rcases List.mem_cons.mp (hN.subset hp) with rfl | hrest
        · exact hc.elim
        · exact conn_gen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)) hc
      | empty hN hpair hcol =>
        rename_i rest p₀ col o₁ o₂
        rcases List.mem_cons.mp (hN.subset hp) with rfl | hrest
        · -- the re-split part: its comparison is `(o₁,o₂) ~ (f,t)`
          have key := fun ho hft => conn_resplit (rest := rest) (col := col) (r := r) (r' := r')
            (o₁ := o₁) (o₂ := o₂) (f := f) (t := t) ho hft
          obtain ⟨col', hl | hl | hl | hl⟩ := hpair <;> cases hl <;>
            rcases hc with ⟨h₁, h₂, rfl, rfl⟩ | ⟨hfz, -⟩
          · exact (key h₁ h₂).1
          · exact absurd hfz (by decide)
          · exact (key h₁ (Ne.symm h₂)).2
          · exact absurd hfz (by decide)
          · exact (key h₂ h₁).1.symm
          · exact absurd hfz (by decide)
          · exact (key h₂ (Ne.symm h₁)).2.symm
          · exact absurd hfz (by decide)
        · exact conn_gen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)) hc
    · rw [hsw]; exact conn_swap N' P
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The value `R̃(i_x, i_y)` of a pair of rows. -/
def pairVal (ρ : Fin e → ℝ) (ℓ : ℕ → Lab k e) (P : ℕ × ℕ) : ℂ := cubeT ρ (ℓ P.1) (ℓ P.2)

/-- **One comparison**: a nonzero vertex function of an empty part forces
equal values `R̃` on the two pairs (the ratio pairing, Section 28). -/
theorem pairVal_eq_of_part {ℓ : ℕ → Lab k e} {cl : κ → R.J} {p : Part ι κ} {P Q : ℕ × ℕ}
    (hv : partVal R ℓ cl p ≠ 0) (hc : Comp p P Q) : pairVal ρ ℓ P = pairVal ρ ℓ Q := by
  cases p with
  | trunk => exact hc.elim
  | empty col fz e₁ e₂ e₃ e₄ =>
    -- reduce to two pairs `(x,y)`, `(z,w)` of opposite signs
    have pr : ∀ x y : Edge, x.2 ≠ y.2 → ∃ u v : ℕ, (∀ c, ev R ℓ (cl col) c x * ev R ℓ (cl col) c y =
        R.V (cl col) (ℓ u) c * conj (R.V (cl col) (ℓ v) c)) ∧
        pairVal ρ ℓ (x.1, y.1) = cubeT ρ (ℓ v) (ℓ u) := by
      intro x y hxy
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      cases x2 <;> cases y2
      · exact absurd rfl hxy
      · exact ⟨y1, x1, fun c => by simp [ev, sgn, mul_comm], rfl⟩
      · exact ⟨x1, y1, fun c => by simp [ev, sgn], cubeT_symm ρ _ _⟩
      · exact absurd rfl hxy
    have gen : ∀ x y z w : Edge, x.2 ≠ y.2 → z.2 ≠ w.2 →
        (∑ c ∈ cols R (cl col), ev R ℓ (cl col) c x * ev R ℓ (cl col) c y *
          (ev R ℓ (cl col) c z * ev R ℓ (cl col) c w)) ≠ 0 →
        pairVal ρ ℓ (x.1, y.1) = pairVal ρ ℓ (z.1, w.1) := by
      intro x y z w hxy hzw hne
      obtain ⟨u, v, huv, hpv⟩ := pr x y hxy
      obtain ⟨u', v', huv', hpv'⟩ := pr z w hzw
      rw [hpv, hpv']
      by_contra hneq
      apply hne
      simp_rw [huv, huv']
      have := R.pairing (cl col) (i₁ := ℓ u) (i₂ := ℓ v) (i₃ := ℓ u') (i₄ := ℓ v') hneq
      rw [← this]
      exact Finset.sum_congr rfl fun c _ => by ring
    rcases hc with ⟨h₁, h₂, rfl, rfl⟩ | ⟨-, h₁, h₂, rfl, rfl⟩
    · refine gen e₁ e₂ e₃ e₄ h₁ h₂ ?_
      simpa [partVal, mul_assoc] using hv
    · refine gen e₁ e₄ e₂ e₃ h₁ h₂ ?_
      have : partVal R ℓ cl (.empty col fz e₁ e₂ e₃ e₄) = ∑ c ∈ cols R (cl col),
          ev R ℓ (cl col) c e₁ * ev R ℓ (cl col) c e₄ *
            (ev R ℓ (cl col) c e₂ * ev R ℓ (cl col) c e₃) := by
        simp only [partVal]; exact Finset.sum_congr rfl fun c _ => by ring
      rwa [this] at hv

/-- **A nonzero value forces equal values along every comparison** (the
chains of Lemma 29.4). -/
theorem pairVal_eq_of_conn {ℓ : ℕ → Lab k e} {cl : κ → R.J} {N : List (Part ι κ)}
    (hv : netVal R ℓ cl N ≠ 0) {P Q : ℕ × ℕ} (h : Conn N P Q) :
    pairVal ρ ℓ P = pairVal ρ ℓ Q := by
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with ⟨p, hp, hc⟩ | hsw
    · refine pairVal_eq_of_part (R := R) (cl := cl) ?_ hc
      intro h0
      apply hv
      exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, h0⟩)
    · rw [hsw]; exact cubeT_symm ρ _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The new part `c^L` of a stage. -/
theorem Step.mem_new {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ} (hs : Step N N' f t r r') :
    ∃ col fz, Part.empty col fz t (r, !t.2) (r', !f.2) f ∈ N' := by
  cases hs with
  | trunk => exact ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | empty => exact ⟨_, _, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-! ### The threaded network -/

/-- **The stages of the threaded gadget** (for Theorem 29.2) on the parts: `h`
stages from the network `N 0` of `G`, stage `m + 1` at the matched pair or
trunk `K`-edges `f (m+1)`, `t (m+1)` with the thread rows
`ρ_m = base + m` and `ρ_(m+1) = base + m + 1`; the hub of `ρ_m` (`m ≥ 1`) is
the row of `f m`, which is the row of `t (m+1)` (the landing dart stays at
that row through the passes). -/
structure History (κ : Type) (R : RatioCube lab ρ K) (h base : ℕ) where
  N : ℕ → List (Part ι κ)
  f : ℕ → Edge
  t : ℕ → Edge
  step : ∀ m < h, Step (N m) (N (m + 1)) (f (m + 1)) (t (m + 1)) (base + m) (base + m + 1)
  hub : ∀ m, 1 ≤ m → m < h → (t (m + 1)).1 = (f m).1

namespace History

variable {h base : ℕ} (H : History κ R h base)

/-- The hub `λ_m` of the thread row `ρ_m`: the row of `t 1` for `m = 0`,
the row of `f m` otherwise. -/
def hub' (m : ℕ) : ℕ := if m = 0 then (H.t 1).1 else (H.f m).1

/-- The hub of stage `m + 1` is the `m`-th hub of the history. -/
theorem hub_t (m : ℕ) (hm : m < h) : (H.t (m + 1)).1 = H.hub' m := by
  unfold hub'
  split_ifs with h0
  · subst h0; rfl
  · exact H.hub m (Nat.pos_of_ne_zero h0) hm

/-- The dart `f` of stage `m + 1` is at the hub of that stage. -/
theorem hub_f (m : ℕ) : (H.f (m + 1)).1 = H.hub' (m + 1) := by
  simp [hub']

/-- **The value at a (twisted) copy** (Lemma 29.3): if every thread row
`ρ_m` carries `σ` of the label of its hub, then `Z_h = n^h Z_0`. -/
theorem netVal_eq {σ : Lab k e → Lab k e} (T : Twist R σ) (ℓ : ℕ → Lab k e) (cl : κ → R.J)
    (hcopy : ∀ m ≤ h, ℓ (base + m) = σ (ℓ (H.hub' m))) :
    netVal R ℓ cl (H.N h) = ((k * 2 ^ e : ℕ) : ℂ) ^ h * netVal R ℓ cl (H.N 0) := by
  suffices ∀ m ≤ h, netVal R ℓ cl (H.N m) = ((k * 2 ^ e : ℕ) : ℂ) ^ m * netVal R ℓ cl (H.N 0) from
    this h le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [netVal_step T ℓ cl (H.step m hm) ?_ ?_, ih (Nat.le_of_succ_le hm), pow_succ]
    · ring
    · rw [hcopy m (Nat.le_of_succ_le hm), H.hub_t m hm]
    · rw [show base + m + 1 = base + (m + 1) by ring, hcopy (m + 1) hm, H.hub_f m]

/-- Connection in the network persists to later stages. -/
theorem conn_mono {m m' : ℕ} (hmm : m ≤ m') (hm' : m' ≤ h) {P Q : ℕ × ℕ} (hc : Conn (H.N m) P Q) :
    Conn (H.N m') P Q := by
  induction m', hmm using Nat.le_induction with
  | base => exact hc
  | succ m' hle ih => exact conn_step (H.step m' hm') (ih (Nat.le_of_succ_le hm'))

/-- **The chain from `δ_0` to `δ_m`** (Lemma 29.3): in the threaded
network the pair (hub, thread row) of every `ρ_m` is compared with that of
`ρ_0`. -/
theorem conn_chain (m : ℕ) (hm : m ≤ h) : Conn (H.N h) (H.hub' 0, base) (H.hub' m, base + m) := by
  induction m with
  | zero => exact Relation.EqvGen.refl _
  | succ m ih =>
    refine (ih (Nat.le_of_succ_le hm)).trans ?_
    obtain ⟨col, fz, hmem⟩ := (H.step m hm).mem_new
    have hc : Conn (H.N (m + 1)) ((H.t (m + 1)).1, base + m)
        (base + m + 1, (H.f (m + 1)).1) :=
      conn_gen hmem (Or.inl ⟨by simp, by simp, rfl, rfl⟩)
    have hc' := H.conn_mono hm le_rfl hc
    rw [H.hub_t m hm, H.hub_f m] at hc'
    rw [show base + (m + 1) = base + m + 1 by ring]
    exact hc'.trans (conn_swap _ _)

/-- **Equal weights along the thread** (Lemma 29.4): a nonzero value of the
threaded network forces `R̃(i_λm, i_ρm) = R̃(i_λ0, i_ρ0)` for every `m`. -/
theorem pairVal_eq (ℓ : ℕ → Lab k e) (cl : κ → R.J) (hv : netVal R ℓ cl (H.N h) ≠ 0) (m : ℕ)
    (hm : m ≤ h) : pairVal ρ ℓ (H.hub' m, base + m) = pairVal ρ ℓ (H.hub' 0, base) :=
  (pairVal_eq_of_conn hv (H.conn_chain m hm)).symm

end History

end SymPlGH.Hardness.Sorted.Thread
