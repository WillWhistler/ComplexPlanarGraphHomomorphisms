module

public import SymPlGH.Decision.Even.Exist.MoreIds2
public import SymPlGH.Decision.Even.CertEntMore

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cube and entrance identities from their laws

Theorem 42.1, tests 1–2, read in the converse direction: the cube identities of a letter from
its cube (`cubeIds_of_laws`), and the identities of the entrance from its laws: `ζ` and the replica of the edge
(`zetaIds_of_laws`), the gauges (`gaugeIds_of_laws`), the matched law of the class vectors (`matchIds_of_laws`),
their transposes (`transIds_of_laws`) and the edge coupon (`edgeIds_of_laws`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-! ### The cube -/

/-- **The cube identities of a letter from its cube.** -/
theorem cubeIds_of_laws {d q : ℕ} {u v : ℕ → ℕ} (hq : 0 < q)
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    {L R Sa Sb : ℕ} (hL : rows L = d * q ∧ cols L = q * d) (hR : rows R = d * q ∧ cols R = q * d)
    (hSa : rows Sa = q * q ∧ cols Sa = q * q) (hSb : rows Sb = q * q ∧ cols Sb = q * q)
    (hc : ∀ y x k l : Fin q, ∀ i j, i < d → j < d →
      ∑ f : Fin q, ∑ c : Fin q, mat Sa (f * q + c) (y * q + x) *
          ∑ m : Fin d, passBlock (mat L) q d k f i m * passBlock (mat R) q d l c m j =
        ∑ v' : Fin q, ∑ k' : Fin q, mat Sb (k * q + l) (v' * q + k') *
          ∑ m : Fin d, passBlock (mat R) q d v' y i m * passBlock (mat L) q d k' x m j) :
    ∀ e ∈ cubeIds d q u v L R Sa Sb, PairAt mat rows cols e := by
  intro e he
  obtain ⟨y, hy, he⟩ := List.mem_flatMap.1 he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  obtain ⟨k, hk, he⟩ := List.mem_flatMap.1 he
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hy hx hk hl
  refine pairAt_of_ev (ev_cubeSide hq hu hv hSa hL hR hy hx hk hl) (ev_cubeSideR hq hu hv hSb hR hL hy hx hk hl)
    fun i hi j hj => ?_
  rw [cubeVal_entry hq hk hl hi hj, cubeValR_entry hq hy hx hi hj]
  exact hc ⟨y, hy⟩ ⟨x, hx⟩ ⟨k, hk⟩ ⟨l, hl⟩ i j hi hj

/-! ### `ζ` and the replica of the edge -/

/-- **The identities of `ζ` and of `H` from their laws.** -/
theorem zetaIds_of_laws {t n P H Z : ℕ} {cExp : List (List ℕ)} {u : ℕ → ℕ}
    (hu : ∀ a < P, rows (u a) = P ∧ cols (u a) = 1 ∧ mat (u a) = unitCol P a) (hH : rows H = P ∧ cols H = P)
    (hZ : rows Z = 1 ∧ cols Z = 1) (hz : ZetaLaws t n P cExp (mat Z 0 0) (mat H)) :
    ∀ e ∈ zetaIds t n P H Z cExp u, PairAt mat rows cols e := by
  have eZ : Ev (fOps mat) rows cols (slotTok Z) (1, 1, mat Z) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) Z
    rwa [hZ.1, hZ.2] at this
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · by_cases ht : t = 0
    · simp only [ht, ↓reduceIte]
      refine pairAt_of_ev eZ (ev_id 1) fun i hi j hj => ?_
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      show mat Z 0 0 = fid 1 0 0
      rw [hz.root ht]
      simp [fid]
    · simp only [ht, ↓reduceIte]
      obtain ⟨X, eX, bX, vX⟩ := ev_powT eZ (2 ^ (t - 1))
      refine pairAt_of_ev eX ev_negOne fun i hi j hj => ?_
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [vX, hz.prim (Nat.pos_of_ne_zero ht)]
      simp [fbox, fid]
  · obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hx hy
    obtain ⟨X, eX, bX, vX⟩ := ev_powT eZ (hExp t n cExp x y)
    obtain ⟨Y, eY, bY, vY⟩ := ev_entX hu (ev_slotH hH) hx hy
    refine pairAt_of_ev eY eX fun i hi j hj => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [vY, vX, hz.entry x y hx hy]

/-! ### The gauges, the matched law and the transposes -/

/-- **The gauge identities from `γ^N = 1`.** -/
theorem gaugeIds_of_laws {q N G : ℕ} {u : ℕ → ℕ}
    (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hG : rows G = q ∧ cols G = 1) (hg : ∀ x < q, mat G x 0 ^ N = 1) :
    ∀ e ∈ gaugeIds q N u G, PairAt mat rows cols e := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hx
  have er := ev_rowToks (hu x hx) hG
  obtain ⟨Y, eY, -, vY⟩ := ev_powT er N
  refine pairAt_of_ev eY (ev_id 1) fun i hi j hj => ?_
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  rw [vY, row_entry hx (mat G) 0 zero_lt_one, hg x hx]
  simp [fOps, fid]

variable {q : ℕ} {u : ℕ → ℕ}

/-- **The transpose identities from `Vᵀ = Vᵀ`.** -/
theorem transIds_of_laws {d V VT : ℕ} {w : ℕ → ℕ}
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (hw : ∀ a < d, rows (w a) = d ∧ cols (w a) = 1 ∧ mat (w a) = unitCol d a)
    (hV : rows V = d ∧ cols V = q) (hVT : rows VT = q ∧ cols VT = d)
    (ht : ∀ a < d, ∀ i < q, mat VT i a = mat V a i) :
    ∀ e ∈ transIds d q u w V VT, PairAt mat rows cols e := by
  have eV : Ev (fOps mat) rows cols (slotTok V) (d, q, mat V) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) V
    rwa [hV.1, hV.2] at this
  have eVT : Ev (fOps mat) rows cols (slotTok VT) (q, d, mat VT) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) VT
    rwa [hVT.1, hVT.2] at this
  intro e he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at ha hi
  obtain ⟨X, eX, bX, vX⟩ := ev_entUV (hu i hi) (hw a ha) eVT hi ha
  obtain ⟨Y, eY, bY, vY⟩ := ev_entUV (hw a ha) (hu i hi) eV ha hi
  refine pairAt_of_ev eX eY fun r hr c hc => ?_
  obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
  obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
  rw [vX, vY, ht a ha i hi]

/-- **The edge identities from the edge law.** -/
theorem edgeIds_of_laws {q dR dL gL gR VTR VTL E C Ci H : ℕ} {u : ℕ → ℕ}
    (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hgL : rows gL = q ∧ cols gL = 1) (hgR : rows gR = q ∧ cols gR = 1) (hVR : rows VTR = q ∧ cols VTR = dR)
    (hVL : rows VTL = q ∧ cols VTL = dL) (hE : rows E = dR * dL ∧ cols E = 1) (hC : rows C = 1 ∧ cols C = 1)
    (hCi : rows Ci = 1 ∧ cols Ci = 1) (hH : rows H = q ∧ cols H = q)
    (hinv : mat C 0 0 * mat Ci 0 0 = 1)
    (hedge : ∀ x < q, ∀ y < q, mat gL x 0 * mat gR y 0 *
      ∑ a ∈ range dR, ∑ b ∈ range dL, mat VTR y a * mat VTL x b * mat E (a * dL + b) 0 =
        mat C 0 0 * mat H x y ^ 2) :
    ∀ e ∈ edgeIds q u gL gR VTR VTL E C Ci H, PairAt mat rows cols e := by
  have sl : ∀ {k r c : ℕ}, rows k = r ∧ cols k = c → Ev (fOps mat) rows cols (slotTok k) (r, c, mat k) := by
    intro k r c hk
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) k
    rwa [hk.1, hk.2] at this
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · refine pairAt_of_ev (Ev.mul (sl hC) (sl hCi) rfl) (ev_id 1) fun i hi j hj => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    show fmul 1 1 1 (mat C) (mat Ci) 0 0 = fid 1 0 0
    rw [fmul11, hinv]
    simp [fid]
  · obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hx hy
    have e1 := Ev.mul (ev_rowToks (hu x hx) hgL) (ev_rowToks (hu y hy) hgR) rfl
    have e2 := Ev.mul (Ev.kron (ev_rowToks (hu y hy) hVR) (ev_rowToks (hu x hx) hVL)) (sl hE) rfl
    have e3 := Ev.mul e1 e2 rfl
    obtain ⟨Y, eY, -, vY⟩ := ev_entX hu (ev_slotH hH) hx hy
    have e4 := Ev.mul (sl hC) (Ev.mul eY eY rfl) rfl
    refine pairAt_of_ev e3 e4 fun i hi j hj => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simp only [fOps, fmul11, vY]
    rw [← pow_two (mat H x y), ← hedge x hx y hy]
    simp only [Nat.mul_one]
    rw [row_entry hx (mat gL) 0 zero_lt_one, row_entry hy (mat gR) 0 zero_lt_one]
    congr 1
    simp only [fmul, Nat.lt_one_iff, and_self, ↓reduceIte]
    rw [Cert.sum_range_mul]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    rw [fkron_row_entry _ _ ha' hb', row_entry hy (mat VTR) a ha', row_entry hx (mat VTL) b hb']

end SymPlGH.Decision.Even.Exist
