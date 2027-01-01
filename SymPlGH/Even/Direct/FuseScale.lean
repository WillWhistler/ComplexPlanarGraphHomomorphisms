module

public import SymPlGH.Even.Direct.FuseSize
public import SymPlGH.Statement.ScalarLedgerGrowth

/-!
# The scale of the fusion as a ledger

Lemmas 14.23 and 14.38 (the count, and the group `S_D` of the fixed constants). The scale of the
fused node of a disk is a product of the scale factors of the
extraction (its transport scales and adjoint product scales) and their inverses: two at every rotation of a node, at
most eight at every juxtaposition, none at a cap (`rotPay`, `tensorPay`, `capNFPay`). When every scale factor is the
value of a ledger whose exponents are at most `C`, the scale of the fused node is the value of a ledger whose exponents
are at most `C` times twenty times the square of the ports, the nodes and the internal ribbons of the disk
(`fusedNode_scale_rep`): an elimination step rotates its two nodes at most their ports, there is one step per internal
ribbon, and the closing juxtaposes the nodes left.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation

section Rep

variable {K : Type} [Field K] {G : Type} [CommGroup G] {k : ℕ} (val : ScalarLedger G k →* K)

/-- A number is the value of a ledger whose exponents are at most `n` in absolute value. -/
def LedgerRep (n : ℕ) (c : K) : Prop := ∃ ℓ : ScalarLedger G k, val ℓ = c ∧ ledgerMagnitude ℓ ≤ n

variable {val}

/-- A ledger representation holds for every larger cost. -/
theorem LedgerRep.mono {n n' : ℕ} {c : K} (h : LedgerRep val n c) (hn : n ≤ n') : LedgerRep val n' c :=
  let ⟨ℓ, e, hℓ⟩ := h
  ⟨ℓ, e, hℓ.trans hn⟩

variable (val) in
/-- The unit has a ledger representation of cost zero. -/
theorem ledgerRep_one : LedgerRep val 0 1 := ⟨1, map_one val, by simp⟩

/-- Ledger representations multiply with added costs. -/
theorem LedgerRep.mul {n n' : ℕ} {c c' : K} (h : LedgerRep val n c) (h' : LedgerRep val n' c') :
    LedgerRep val (n + n') (c * c') := by
  obtain ⟨ℓ, e, hℓ⟩ := h
  obtain ⟨ℓ', e', hℓ'⟩ := h'
  refine ⟨ℓ * ℓ', by rw [map_mul, e, e'], (ledgerMagnitude_mul ℓ ℓ').trans (Nat.add_le_add hℓ hℓ')⟩

/-- The inverse of a represented ledger has the same cost. -/
theorem LedgerRep.inv {n : ℕ} {c : K} (h : LedgerRep val n c) : LedgerRep val n c⁻¹ := by
  obtain ⟨ℓ, e, hℓ⟩ := h
  refine ⟨ℓ⁻¹, ?_, ?_⟩
  · have one : val ℓ * val ℓ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [← e]
    exact eq_inv_of_mul_eq_one_right one
  · have := ledgerMagnitude_div (1 : ScalarLedger G k) ℓ
    rw [one_div, ledgerMagnitude_one, Nat.zero_add] at this
    exact this.trans hℓ

variable (val) in
/-- The least bound on the exponents of a ledger with value `c`, `0` if there is none. -/
def ledgerCost (c : K) : ℕ := sInf {n | LedgerRep val n c}

/-- The ledger cost of a representable ledger represents it. -/
theorem ledgerCost_spec {c : K} (h : ∃ n, LedgerRep val n c) : LedgerRep val (ledgerCost val c) c :=
  Nat.sInf_mem (show Set.Nonempty {n | LedgerRep val n c} from h)

/-- The ledger cost is at most any cost of a representation. -/
theorem ledgerCost_le {n : ℕ} {c : K} (h : LedgerRep val n c) : ledgerCost val c ≤ n :=
  Nat.sInf_le h

end Rep

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)
  {G : Type} [CommGroup G] {k : ℕ} {val : ScalarLedger G k →* K} {C : ℕ}

/-- The scale factors of the extraction: its transport scales and its adjoint product scales. -/
def scaleFactors : Set K :=
  Set.range (fun p : Word × ℕ => ((X.transportScale p.1 p.2 : Kˣ) : K)) ∪
    Set.range (fun p : ℕ × ℕ => ((X.productAdjointScale p.1 p.2 : Kˣ) : K))

variable {X}

/-- Every scale factor of the extraction is the value of a ledger whose exponents are at most `C`. -/
def FactorsRep (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (C : ℕ) : Prop :=
  ∀ φ ∈ X.scaleFactors, LedgerRep val C φ

/-- Transport scales are represented at cost `C`. -/
theorem FactorsRep.transport (h : FactorsRep X val C) (Xw : Word) (a : ℕ) :
    LedgerRep val C ((X.transportScale Xw a : Kˣ) : K) :=
  h _ (Or.inl ⟨(Xw, a), rfl⟩)

/-- Product adjoint scales are represented at cost `C`. -/
theorem FactorsRep.adjoint (h : FactorsRep X val C) (a b : ℕ) :
    LedgerRep val C ((X.productAdjointScale a b : Kˣ) : K) :=
  h _ (Or.inr ⟨(a, b), rfl⟩)

/-- Transition scales are represented at cost `C`. -/
theorem FactorsRep.tau_rep (h : FactorsRep X val C) (Xw : Word) (o : Option ℕ) :
    LedgerRep val C (X.tauScale Xw o) := by
  cases o with
  | none => exact (ledgerRep_one val).mono (Nat.zero_le _)
  | some ω =>
      by_cases hX : Xw = []
      · simp only [tauScale, hX, ↓reduceIte]
        exact (ledgerRep_one val).mono (Nat.zero_le _)
      simp only [tauScale, hX, ↓reduceIte, Units.val_inv_eq_inv_val]
      exact (h.transport Xw _).inv

/-- Vacuum join scales are represented at cost `C`. -/
theorem FactorsRep.vjoin_rep (h : FactorsRep X val C) (ω : ℕ) (o : Option ℕ) :
    LedgerRep val C (X.vjoinScale ω o) := by
  cases o with
  | none => exact (ledgerRep_one val).mono (Nat.zero_le _)
  | some ω₂ => exact h.adjoint _ _

/-- Vacuum prepend scales are represented at cost `2 C`. -/
theorem FactorsRep.vprepend_rep (h : FactorsRep X val C) (F : FuseAddrs) (ws : WordProgram) (o : Option ℕ) (s : Bool)
    (fb fa : Option ℕ) : LedgerRep val (2 * C) (X.vprependScale F ws o s fb fa) := by
  unfold vprependScale
  cases o with
  | none => exact (ledgerRep_one val).mono (Nat.zero_le _)
  | some ω =>
      dsimp only
      split_ifs
      · exact (h.vjoin_rep ω fb).mono (by omega)
      · exact ((h.tau_rep _ fb).mul (h.vjoin_rep ω fa)).mono (by omega)

/-- The vacuum normal form scale is represented at cost linear in the number of factors. -/
theorem FactorsRep.vnorm_rep (h : FactorsRep X val C) (F : FuseAddrs) (ws : WordProgram) :
    ∀ fs : List (Option ℕ × Bool), LedgerRep val (2 * C * fs.length) (X.vnormScale F ws fs)
  | [] => (ledgerRep_one val).mono (Nat.zero_le _)
  | (o, s) :: fs => by
      have ih := h.vnorm_rep F ws fs
      simp only [vnormScale]
      refine ((h.vprepend_rep F ws o s _ _).mul ih).mono ?_
      simp only [List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]
      omega

variable (F : FuseAddrs) (ws : WordProgram) (pa : ℕ × Bool → ℕ)

/-- Rotating a payload adds at most `2 C` to the cost of its scale. -/
theorem FactorsRep.rotPay_rep (h : FactorsRep X val C) (p : ℕ × Bool) (rest : List (ℕ × Bool)) (pay : NFPay K)
    {n : ℕ} (hp : LedgerRep val n pay.scale) : LedgerRep val (n + 2 * C) (X.rotPay F ws pa p rest pay).scale := by
  show LedgerRep val (n + 2 * C) (pay.scale *
    (X.tauScale (ws.word (pa (p.1, !p.2))) pay.fb * X.tauScale (ws.word (pa (p.1, !p.2))) pay.fa)⁻¹)
  exact hp.mul ((h.tau_rep _ _).mul (h.tau_rep _ _)).inv |>.mono (by omega)

/-- The tensor of payloads adds the costs of their scales plus a constant. -/
theorem FactorsRep.tensorPay_rep (h : FactorsRep X val C) (pay₁ pay₂ : NFPay K) {n₁ n₂ : ℕ}
    (h₁ : LedgerRep val n₁ pay₁.scale) (h₂ : LedgerRep val n₂ pay₂.scale) :
    LedgerRep val (n₁ + n₂ + 8 * C) (X.tensorPay F ws pay₁ pay₂).scale := by
  show LedgerRep val (n₁ + n₂ + 8 * C) (pay₁.scale * pay₂.scale *
    (X.vnormScale F ws [(pay₁.fb, true), (pay₁.fa, false), (pay₂.fb, true), (pay₂.fa, false)])⁻¹)
  refine ((h₁.mul h₂).mul (h.vnorm_rep F ws _).inv).mono ?_
  simp only [List.length_cons, List.length_nil]
  omega

omit [Field K] [StarRing K] in
/-- Capping a payload keeps its scale. -/
theorem capNFPay_scale (q' : ℕ × Bool) (L R : List (ℕ × Bool)) (pay : NFPay K) :
    (capNFPay F pa q' L R pay).scale = pay.scale := rfl

/-- Iterated rotation adds a cost linear in the number of rotations. -/
theorem FactorsRep.rotKNF_rep (h : FactorsRep X val C) :
    ∀ (j : ℕ) (x : List (ℕ × Bool) × NFPay K) {n : ℕ}, LedgerRep val n x.2.scale →
      LedgerRep val (n + 2 * C * j) (X.rotKNF F ws pa j x).2.scale
  | 0, x, n, hx => by simpa [rotKNF] using hx
  | _ + 1, ([], pay), n, hx => by
      simp only [rotKNF]
      exact hx.mono (by omega)
  | j + 1, (p :: row, pay), n, hx => by
      rw [rotKNF]
      refine (h.rotKNF_rep j _ (h.rotPay_rep F ws pa p row pay hx)).mono ?_
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Fusing two nodes adds the costs of their scales plus a term linear in the ports. -/
theorem FactorsRep.fuseNF_rep (h : FactorsRep X val C) (p : ℕ × Bool) (x y : List (ℕ × Bool) × NFPay K) {a b : ℕ}
    (hx : LedgerRep val a x.2.scale) (hy : LedgerRep val b y.2.scale) :
    LedgerRep val (a + b + 2 * C * (x.1.length + y.1.length + 1) + 8 * C) (X.fuseNF F ws pa p x y).2.scale := by
  have kx : x.1.idxOf p ≤ x.1.length := List.idxOf_le_length
  have ky : y.1.idxOf (Direct.mate p) ≤ y.1.length := List.idxOf_le_length
  have rx := h.rotKNF_rep F ws pa (x.1.idxOf p) x hx
  have ry := h.rotKNF_rep F ws pa (y.1.idxOf (Direct.mate p) + 1) y hy
  have t := h.tensorPay_rep F ws _ _ ry rx
  unfold fuseNF
  dsimp only
  rw [capNFPay_scale]
  refine t.mono ?_
  have e₁ : 2 * C * (y.1.idxOf (Direct.mate p) + 1) ≤ 2 * C * (y.1.length + 1) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : 2 * C * x.1.idxOf p ≤ 2 * C * x.1.length := Nat.mul_le_mul_left _ kx
  have e₃ : 2 * C * (x.1.length + y.1.length + 1) = 2 * C * x.1.length + 2 * C * (y.1.length + 1) := by ring
  omega

/-- Capping a loop adds a cost linear in the ports. -/
theorem FactorsRep.capLoopNF_rep (h : FactorsRep X val C) (p : ℕ × Bool) (x : List (ℕ × Bool) × NFPay K) {a : ℕ}
    (hx : LedgerRep val a x.2.scale) :
    LedgerRep val (a + 2 * C * x.1.length) (X.capLoopNF F ws pa p x).2.scale := by
  have kx : x.1.idxOf p ≤ x.1.length := List.idxOf_le_length
  have rx := h.rotKNF_rep F ws pa (x.1.idxOf p) x hx
  unfold capLoopNF
  dsimp only
  rw [capNFPay_scale]
  exact rx.mono (by have := Nat.mul_le_mul_left (2 * C) kx; omega)

variable (val) in
/-- The least bounds of the ledgers of the scales of a list of nodes, summed. -/
def nodesCost (nodes : List (List (ℕ × Bool) × NFPay K)) : ℕ :=
  (nodes.map fun x => ledgerCost val x.2.scale).sum

/-- An elimination step keeps the scales representable with bounded cost growth. -/
theorem FactorsRep.elimStepNF_rep (h : FactorsRep X val C) (nodes : List (List (ℕ × Bool) × NFPay K))
    (hn : ∀ x ∈ nodes, ∃ c, LedgerRep val c x.2.scale) :
    (∀ x ∈ X.elimStepNF F ws pa nodes, ∃ c, LedgerRep val c x.2.scale) ∧
      nodesCost val (X.elimStepNF F ws pa nodes) ≤
        nodesCost val nodes + 2 * C * (nfPorts nodes + 1) + 8 * C := by
  unfold elimStepNF
  split
  · rename_i p x y rest hs
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hs
    have hx := ledgerCost_spec (hn x (perm.symm.subset List.mem_cons_self))
    have hy := ledgerCost_spec (hn y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    have f := h.fuseNF_rep F ws pa p x y hx hy
    have hc : nodesCost val nodes = ledgerCost val x.2.scale + ledgerCost val y.2.scale + nodesCost val rest := by
      simp only [nodesCost]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]; omega
    have hp : nfPorts nodes = x.1.length + y.1.length + nfPorts rest := by
      simp only [nfPorts]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]; omega
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨_, f⟩
      · exact hn z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    · have fc := ledgerCost_le f
      have mono : 2 * C * (x.1.length + y.1.length + 1) ≤ 2 * C * (nfPorts nodes + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [nodesCost, List.map_cons, List.sum_cons] at hc ⊢
      omega
  · split
    · rename_i p x rest hs
      obtain ⟨perm, -, -⟩ := capSplit_spec hs
      have hx := ledgerCost_spec (hn x (perm.symm.subset List.mem_cons_self))
      have f := h.capLoopNF_rep F ws pa p x hx
      have hc : nodesCost val nodes = ledgerCost val x.2.scale + nodesCost val rest := by
        simp only [nodesCost]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
      have hp : nfPorts nodes = x.1.length + nfPorts rest := by
        simp only [nfPorts]; rw [(perm.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
      refine ⟨fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨_, f⟩
        · exact hn z (perm.symm.subset (List.mem_cons_of_mem _ hz))
      · have fc := ledgerCost_le f
        have mono : 2 * C * x.1.length ≤ 2 * C * (nfPorts nodes + 1) := Nat.mul_le_mul_left _ (by omega)
        simp only [nodesCost, List.map_cons, List.sum_cons] at hc ⊢
        omega
    · exact ⟨hn, by omega⟩

/-- Elimination keeps the scales representable with bounded cost growth. -/
theorem FactorsRep.eliminateNF_rep (h : FactorsRep X val C) :
    ∀ (j : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, ∃ c, LedgerRep val c x.2.scale) →
      (∀ x ∈ X.eliminateNF F ws pa j nodes, ∃ c, LedgerRep val c x.2.scale) ∧
        nodesCost val (X.eliminateNF F ws pa j nodes) ≤
          nodesCost val nodes + j * (2 * C * (nfPorts nodes + 1) + 8 * C)
  | 0, nodes, hn => by simpa [eliminateNF] using hn
  | j + 1, nodes, hn => by
      obtain ⟨r₁, c₁⟩ := h.elimStepNF_rep F ws pa nodes hn
      obtain ⟨r₂, c₂⟩ := h.eliminateNF_rep j (X.elimStepNF F ws pa nodes) r₁
      have p₁ := (X.elimStepNF_bound F ws pa nodes).1
      have mono : j * (2 * C * (nfPorts (X.elimStepNF F ws pa nodes) + 1) + 8 * C) ≤
          j * (2 * C * (nfPorts nodes + 1) + 8 * C) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
      rw [eliminateNF]
      refine ⟨r₂, ?_⟩
      rw [Nat.succ_mul]
      omega

/-- Closing nodes gives a representable scale. -/
theorem FactorsRep.closeNF_rep (h : FactorsRep X val C) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, ∃ c, LedgerRep val c x.2.scale) →
      LedgerRep val (nodesCost val nodes + 8 * C * nodes.length) (X.closeNF F ws nodes).2.scale
  | [], _ => by
      simp only [closeNF, nodesCost, List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
      exact ledgerRep_one val
  | x :: xs, hn => by
      have hx := ledgerCost_spec (hn x List.mem_cons_self)
      have ih := h.closeNF_rep xs fun z hz => hn z (List.mem_cons_of_mem _ hz)
      have t := h.tensorPay_rep F ws x.2 (X.closeNF F ws xs).2 hx ih
      simp only [closeNF]
      refine t.mono ?_
      simp only [nodesCost, List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- The initial payload has scale one. -/
theorem initPay_scale (rowAddr : ℕ → ℕ) (i : ℕ) (v : MacroVertex) : (initPay T F pa rowAddr i v).scale = 1 := by
  unfold initPay
  split
  · split_ifs <;> rfl
  · rfl
  · rfl

variable (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))

/-- Every node at the start of the fusion has scale one. -/
theorem fuseStart_scale : ∀ x ∈ X.fuseStart m O IO Bd, x.2.scale = 1 := by
  intro x hx
  unfold fuseStart at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
  exact initPay_scale _ _ _ _ _

/-- **The scale of the fused node of a disk is the value of a ledger** (for Lemma 14.13) whose exponents are at
most `C` times twenty times the square of the ports, the nodes and the internal ribbons of the disk, when every scale
factor of the extraction is the value of a ledger whose exponents are at most `C`. -/
theorem FactorsRep.fusedNode_rep (h : FactorsRep X val C) :
    LedgerRep val (C * (20 * (nodeSum (fun v => v.2.length) O + O.length + IO.length + 1) ^ 2))
      (X.fusedNode m O IO Bd).2.scale := by
  obtain ⟨sp, -, sl⟩ := X.fuseStart_bound m O IO Bd
  have s₁ : ∀ x ∈ X.fuseStart m O IO Bd, ∃ c, LedgerRep val c x.2.scale := fun x hx =>
    ⟨0, by rw [X.fuseStart_scale m O IO Bd x hx]; exact ledgerRep_one val⟩
  have c₀ : nodesCost val (X.fuseStart m O IO Bd) = 0 := by
    unfold nodesCost
    refine List.sum_eq_zero fun c hc => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    rw [X.fuseStart_scale m O IO Bd x hx]
    exact Nat.le_zero.mp (ledgerCost_le (ledgerRep_one val))
  obtain ⟨r₂, c₂⟩ := h.eliminateNF_rep (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd)
    IO.length (X.fuseStart m O IO Bd) s₁
  obtain ⟨ep, -, el⟩ := X.eliminateNF_bound (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
    (X.fusePA m O IO Bd) IO.length (X.fuseStart m O IO Bd)
  have cl := h.closeNF_rep (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
    (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
      (X.fuseStart m O IO Bd)) r₂
  have len := X.closeNF_length (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
    (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
      (X.fuseStart m O IO Bd))
  have rot := h.rotKNF_rep (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd)
    ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0, false))) (X.fusedClosed m O IO Bd) cl
  have kC : (X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0, false)) ≤ (X.fusedClosed m O IO Bd).1.length :=
    List.idxOf_le_length
  unfold fusedNode
  refine rot.mono ?_
  unfold fusedClosed at kC ⊢
  rw [len] at kC
  rw [sp] at ep c₂
  rw [sl] at el
  rw [c₀] at c₂
  generalize nodeSum (fun v => v.2.length) O = P at ep c₂ ⊢
  generalize (X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
    (X.fuseStart m O IO Bd)) = E at ep c₂ el kC ⊢
  have a₁ : 8 * C * E.length ≤ 8 * C * O.length := Nat.mul_le_mul_left _ el
  have a₂ : 2 * C * ((X.closeNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) E).1.idxOf
      (Bd.headD (0, false))) ≤ 2 * C * P := Nat.mul_le_mul_left _ (kC.trans ep)
  have a₃ : IO.length * (2 * C * (P + 1) + 8 * C) + 8 * C * O.length + 2 * C * P ≤
      C * (20 * (P + O.length + IO.length + 1) ^ 2) := by
    have e : IO.length * (2 * C * (P + 1) + 8 * C) + 8 * C * O.length + 2 * C * P =
        C * (2 * (IO.length * P) + 10 * IO.length + 8 * O.length + 2 * P) := by ring
    rw [e]
    refine Nat.mul_le_mul_left _ ?_
    have q₁ : IO.length * P ≤ (P + O.length + IO.length + 1) ^ 2 := by
      calc IO.length * P ≤ (P + O.length + IO.length + 1) * (P + O.length + IO.length + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = (P + O.length + IO.length + 1) ^ 2 := (sq _).symm
    have q₂ : P + O.length + IO.length + 1 ≤ (P + O.length + IO.length + 1) ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    omega
  omega

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
