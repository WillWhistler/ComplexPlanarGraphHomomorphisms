module

public import SymPlGH.Decision.Even.CertEntrance

@[expose] public section

attribute [local simp] Function.swap

/-!
# Identities of the strings, the gauges and the edge coupon of the entrance

Theorem 42.1 (test 1: `H_{xy}² = β_x β_y K_{I(x),J(y)}`), with Lemmas 14.13 and 14.20. The coupons
of the entrance are stored as matrices of the
certificate:

* a **string** of a shore and a grade is a word `W` with its class vectors stored as the columns of a
  `dim W × q` slot `V` (`V(y, i) = v_i(y)`), with a `q × dim W` slot `Vᵀ` holding the transpose; the
  matched identity of the own passage on the string is `h^W_{ki} V e_i = [k = i] V e_i` (`matchIds`,
  `matched_of_ids`), and the transpose identities are `e_iᵀ Vᵀ e_a = e_aᵀ V e_i` (`transIds`, `trans_of_ids`);
* a **gauge** of a shore is a `q × 1` slot `γ` with `γ(x)^N = 1` (`gaugeIds`, `gauge_of_ids`);
* the **edge coupon** is a state `E` on `W_R ++ W_L` (the strings of grade one), a `dim × 1` slot, with a
  `1 × 1` constant `e` invertible by a second slot, and the identity
  `γ_L(x) γ_R(y) (e_yᵀ V_Rᵀ ⊗ e_xᵀ V_Lᵀ) E = e · H_{xy}²` (`edgeIds`, `edge_of_ids`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Finset SymPlGH.Record.Direct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- The entry `(a, b)` of a token expression with unit columns `ua` for the rows and `ub` for the columns. -/
def entUV (ua ub : ℕ → ℕ) (X : List MTok) (a b : ℕ) : List MTok :=
  bin (bin (slotTok (ua a) ++ [(4, 0, 0)]) X 2) (slotTok (ub b)) 2

/-- The column `V e_i` of a slot. -/
def colToks (V ui : ℕ) : List MTok := bin (slotTok V) (slotTok ui) 2

/-- The entry of `F` at `(a, b)` read through unit columns evaluates to a `1 × 1` matrix holding
    that entry. -/
theorem ev_entUV {ua ub : ℕ → ℕ} {r c a b : ℕ} {X : List MTok} {F : FM}
    (hua : rows (ua a) = r ∧ cols (ua a) = 1 ∧ mat (ua a) = unitCol r a)
    (hub : rows (ub b) = c ∧ cols (ub b) = 1 ∧ mat (ub b) = unitCol c b)
    (hX : Ev (fOps mat) rows cols X (r, c, F)) (ha : a < r) (hb : b < c) :
    ∃ Y : FM, Ev (fOps mat) rows cols (entUV ua ub X a b) (1, 1, Y) ∧ Boxed 1 1 Y ∧ Y 0 0 = F a b := by
  refine ⟨_, ev_entryToks ⟨hua.1, hua.2.1⟩ hX ⟨hub.1, hub.2.1⟩, boxed_fmul _ _ _ _ _, ?_⟩
  rw [hua.2.2, hub.2.2]
  exact entryToks_apply ha hb _

/-- Row `j` of `D` read through a unit column evaluates to that row. -/
theorem ev_rowToks {q c j D : ℕ} {u : ℕ → ℕ} (hu : rows (u j) = q ∧ cols (u j) = 1 ∧ mat (u j) = unitCol q j)
    (hD : rows D = q ∧ cols D = c) :
    Ev (fOps mat) rows cols (rowToks (u j) D) (1, c, fmul 1 q c (fadj q 1 (unitCol q j)) (mat D)) := by
  have e := Ev.mul (Ev.adj (ev_slot (o := fOps mat) (rows := rows) (cols := cols) (u j)))
    (ev_slot (o := fOps mat) (rows := rows) (cols := cols) D) (by simp only; rw [hu.1, hD.1])
  refine e.congr ?_
  simp [hu.1, hu.2.1, hu.2.2, hD.2, fOps]

/-- Column `i` of `V` read through a unit column evaluates to that column. -/
theorem ev_colToks {d q i V : ℕ} {u : ℕ → ℕ} (hu : rows (u i) = q ∧ cols (u i) = 1 ∧ mat (u i) = unitCol q i)
    (hV : rows V = d ∧ cols V = q) :
    Ev (fOps mat) rows cols (colToks V (u i)) (d, 1, fmul d q 1 (mat V) (unitCol q i)) := by
  have e := Ev.mul (ev_slot (o := fOps mat) (rows := rows) (cols := cols) V)
    (ev_slot (o := fOps mat) (rows := rows) (cols := cols) (u i)) (by simp only; rw [hV.2, hu.1])
  refine e.congr ?_
  simp [hu.2.1, hu.2.2, hV.1, hV.2, fOps]

/-- The `a`-th entry of `M` times the unit column `i` is `M a i`. -/
theorem col_entry {d q i a : ℕ} (hi : i < q) (ha : a < d) (M : FM) : fmul d q 1 M (unitCol q i) a 0 = M a i := by
  simp only [fmul, ha, Nat.lt_one_iff, and_self, ↓reduceIte, unitCol]
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

/-- The `b`-th entry of the adjoint unit column `j` times `M` is `M j b`. -/
theorem row_entry' {q c j b : ℕ} (hj : j < q) (hb : b < c) (M : FM) :
    fmul 1 q c (fadj q 1 (unitCol q j)) M 0 b = M j b := row_entry hj M b hb

/-! ### Powers of a `1 × 1` entry -/

/-- **The gauge identities**: `γ(x)^N = 1` for the colours `x < q` of a `q × 1` slot `γ`. The certificate takes
`N = h`, the full period of the cyclic datum (the replica degree is `h + 2`, Lemma 41.2); `γ^h = 1` follows from
the test `β^{h/2} = 1` of Theorem 42.1 test 1, and nothing here uses `N = h/2`. -/
def gaugeIds (q N : ℕ) (u : ℕ → ℕ) (G : ℕ) : List (List MTok × List MTok) :=
  (List.range q).map fun x => (powT (bin (slotTok (u x) ++ [(4, 0, 0)]) (slotTok G) 2) N, [(1, 1, 0)])

/-- When the gauge identities hold, every entry of the gauge column is an `N`-th root of unity. -/
theorem gauge_of_ids {q N G : ℕ} {u : ℕ → ℕ} (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hG : rows G = q ∧ cols G = 1) (h : ∀ e ∈ gaugeIds q N u G, PairAt mat rows cols e) :
    ∀ x < q, mat G x 0 ^ N = 1 := by
  intro x hx
  have er := ev_rowToks (hu x hx) hG
  obtain ⟨Y, eY, -, vY⟩ := ev_powT er N
  have := pairAt_eq eY (ev_id 1) (h _ (List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩))
  have e := congrFun (congrFun this 0) 0
  simp only [fbox, zero_lt_one, and_self, ↓reduceIte] at e
  rw [e, row_entry hx (mat G) 0 zero_lt_one] at vY
  rw [← vY]
  simp [fOps, fid]

/-! ### The matched identity of a string -/

variable (q : ℕ) (u : ℕ → ℕ)

variable {q u} (dim : ℕ → ℕ) (slotOf : Letter → ℕ)

/-! ### Transposes -/

/-- **The transpose identities** `e_iᵀ Vᵀ e_a = e_aᵀ V e_i` of a `d × q` slot `V` and a `q × d` slot `Vᵀ`, with
the unit columns `w` of length `d`. -/
def transIds (d : ℕ) (q : ℕ) (u w : ℕ → ℕ) (V VT : ℕ) : List (List MTok × List MTok) :=
  (List.range d).flatMap fun a => (List.range q).map fun i => (entUV u w (slotTok VT) i a, entUV w u (slotTok V) a i)

/-- When the transition identities hold, the matrix in slot `VT` is the transpose of the matrix in
    slot `V`. -/
theorem trans_of_ids {d V VT : ℕ} {w : ℕ → ℕ} (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hw : ∀ a < d, rows (w a) = d ∧ cols (w a) = 1 ∧ mat (w a) = unitCol d a)
    (hV : rows V = d ∧ cols V = q) (hVT : rows VT = q ∧ cols VT = d)
    (h : ∀ e ∈ transIds d q u w V VT, PairAt mat rows cols e) :
    ∀ a < d, ∀ i < q, mat VT i a = mat V a i := by
  intro a ha i hi
  have eV : Ev (fOps mat) rows cols (slotTok V) (d, q, mat V) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) V
    rwa [hV.1, hV.2] at this
  have eVT : Ev (fOps mat) rows cols (slotTok VT) (q, d, mat VT) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) VT
    rwa [hVT.1, hVT.2] at this
  obtain ⟨X, eX, bX, vX⟩ := ev_entUV (hu i hi) (hw a ha) eVT hi ha
  obtain ⟨Y, eY, bY, vY⟩ := ev_entUV (hw a ha) (hu i hi) eV ha hi
  have hm : (entUV u w (slotTok VT) i a, entUV w u (slotTok V) a i) ∈ transIds d q u w V VT :=
    List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩
  have := pairAt_eq eX eY (h _ hm)
  rw [fbox_of_boxed bX, fbox_of_boxed bY] at this
  rw [← vX, ← vY, this]

/-! ### The edge coupon -/

/-- The left side `γ_L(x) γ_R(y) (e_yᵀ V_Rᵀ ⊗ e_xᵀ V_Lᵀ) E` of the edge identity. -/
def edgeLhs (u : ℕ → ℕ) (gL gR VTR VTL E x y : ℕ) : List MTok :=
  bin (bin (rowToks (u x) gL) (rowToks (u y) gR) 2) (bin (bin (rowToks (u y) VTR) (rowToks (u x) VTL) 3) (slotTok E) 2) 2

/-- **The edge identities**: `e · e' = 1` for the constant `e` (slot `C`) and its inverse (slot `Ci`), and
`γ_L(x) γ_R(y) (e_yᵀ V_Rᵀ ⊗ e_xᵀ V_Lᵀ) E = e · H_{xy}²` for the colours `x, y < q`. -/
def edgeIds (q : ℕ) (u : ℕ → ℕ) (gL gR VTR VTL E C Ci H : ℕ) : List (List MTok × List MTok) :=
  (bin (slotTok C) (slotTok Ci) 2, [(1, 1, 0)]) ::
  ((List.range q).flatMap fun x => (List.range q).map fun y =>
    (edgeLhs u gL gR VTR VTL E x y, bin (slotTok C) (bin (entX u (slotTok H) x y) (entX u (slotTok H) x y) 2) 2))

/-- The entry at `a dL + b` of the Kronecker product of two rows is the product of their entries. -/
theorem fkron_row_entry {dR dL : ℕ} (A B : FM) {a b : ℕ} (ha : a < dR) (hb : b < dL) :
    fkron 1 dR 1 dL A B 0 (a * dL + b) = A 0 a * B 0 b := by
  have hL : 0 < dL := by omega
  have hab : a * dL + b < dR * dL := by nlinarith
  have h1 : (a * dL + b) / dL = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hb, zero_add]
  have h2 : (a * dL + b) % dL = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  simp only [fkron, Nat.lt_one_iff, mul_one, hab, and_self, ↓reduceIte, h1, h2, Nat.zero_div, Nat.zero_mod]

/-- **The edge identities give the edge law** (Lemma 14.13): the constant is invertible, and the gauges, the
class vectors of grade one (through their transposes) and the edge coupon give `e · H_{xy}²`. -/
theorem edge_of_ids {q dR dL gL gR VTR VTL E C Ci H : ℕ} {u : ℕ → ℕ}
    (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hgL : rows gL = q ∧ cols gL = 1) (hgR : rows gR = q ∧ cols gR = 1) (hVR : rows VTR = q ∧ cols VTR = dR)
    (hVL : rows VTL = q ∧ cols VTL = dL) (hE : rows E = dR * dL ∧ cols E = 1) (hC : rows C = 1 ∧ cols C = 1)
    (hCi : rows Ci = 1 ∧ cols Ci = 1) (hH : rows H = q ∧ cols H = q)
    (h : ∀ e ∈ edgeIds q u gL gR VTR VTL E C Ci H, PairAt mat rows cols e) :
    mat C 0 0 * mat Ci 0 0 = 1 ∧
    ∀ x < q, ∀ y < q, mat gL x 0 * mat gR y 0 *
      ∑ a ∈ range dR, ∑ b ∈ range dL, mat VTR y a * mat VTL x b * mat E (a * dL + b) 0 =
        mat C 0 0 * mat H x y ^ 2 := by
  have sl : ∀ {k r c : ℕ}, rows k = r ∧ cols k = c → Ev (fOps mat) rows cols (slotTok k) (r, c, mat k) := by
    intro k r c hk
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) k
    rwa [hk.1, hk.2] at this
  refine ⟨?_, fun x hx y hy => ?_⟩
  · have := pairAt_eq (Ev.mul (sl hC) (sl hCi) rfl) (ev_id 1) (h _ List.mem_cons_self)
    have e := congrFun (congrFun this 0) 0
    simpa [fbox, fOps, fmul11, fid] using e
  · have hm : (edgeLhs u gL gR VTR VTL E x y,
        bin (slotTok C) (bin (entX u (slotTok H) x y) (entX u (slotTok H) x y) 2) 2) ∈
          edgeIds q u gL gR VTR VTL E C Ci H :=
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx,
        List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩)
    have e1 := Ev.mul (ev_rowToks (hu x hx) hgL) (ev_rowToks (hu y hy) hgR) rfl
    have e2 := Ev.mul (Ev.kron (ev_rowToks (hu y hy) hVR) (ev_rowToks (hu x hx) hVL)) (sl hE) rfl
    have e3 := Ev.mul e1 e2 rfl
    obtain ⟨Y, eY, -, vY⟩ := ev_entX hu (ev_slotH hH) hx hy
    have e4 := Ev.mul (sl hC) (Ev.mul eY eY rfl) rfl
    have := pairAt_eq e3 e4 (h _ hm)
    have e := congrFun (congrFun this 0) 0
    simp only [fbox, zero_lt_one, and_self, ↓reduceIte, fOps, fmul11, vY] at e
    rw [pow_two, ← e]
    simp only [Nat.mul_one]
    rw [row_entry hx (mat gL) 0 zero_lt_one, row_entry hy (mat gR) 0 zero_lt_one]
    congr 1
    simp only [fmul, Nat.lt_one_iff, and_self, ↓reduceIte]
    rw [sum_range_mul]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    rw [fkron_row_entry _ _ ha' hb', row_entry hy (mat VTR) a ha', row_entry hx (mat VTL) b hb']

end SymPlGH.Decision.Even.Cert
