module

public import SymPlGH.Even.Direct.Core.CoreFusePay
public import SymPlGH.Even.Direct.GatherFuseRecord

/-!
# The steps of the fusion with ledgers of their scales

Lemmas 14.23 and 14.37 (Section 14): the fusion of a disk rotates its nodes
(`rotKL`), fuses two nodes along a ribbon (`fuseL`), caps a ribbon with adjacent ends at one node (`capLoopL`), runs
the greedy elimination of the internal ribbons (`elimStepL`, `eliminateL`) and juxtaposes the nodes left
(`closeL`), every payload carrying the ledger of its scale. Read off the context of the fusion and the tables, these
are the steps of the fusion with the value of the ledger for the scale (`LoopEnv.eliminateL_eq`, `LoopEnv.closeL_eq`,
`LoopEnv.rotKL_eq`), while the ports of the nodes lie on the ribbons of the disk and their factors are of their shores
(`FuseNodeOK`), which every step keeps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Record SymPlGH.Record.Direct

/-- A node of the fusion with the ledger of its scale: its row and its payload. -/
abbrev NodeL (G : Type) [CommGroup G] (k : ℕ) := List (ℕ × Bool) × PayL G k

section Mirror

variable (tab : FuseTables) {G : Type} [CommGroup G] {k : ℕ} (lt : ScaleLedgers G k) (c : FCtx)

/-- **Rotating a node by `n` ports.** -/
def rotKL : ℕ → NodeL G k → NodeL G k
  | 0, x => x
  | _ + 1, ([], q) => ([], q)
  | n + 1, (p :: row, q) => rotKL n (row ++ [p], rotPayL tab lt c p row q)

/-- **The fusion of two nodes along a ribbon.** -/
def fuseL (p : ℕ × Bool) (x y : NodeL G k) : NodeL G k :=
  ((rotKL tab lt c (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++ (rotKL tab lt c (x.1.idxOf p) x).1.tail,
    capPayL tab c p (rotKL tab lt c (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast
      (rotKL tab lt c (x.1.idxOf p) x).1.tail
      (tensorPayL tab lt c (rotKL tab lt c (y.1.idxOf (Direct.mate p) + 1) y).2 (rotKL tab lt c (x.1.idxOf p) x).2))

/-- **The cap of a ribbon with adjacent ends at one node.** -/
def capLoopL (p : ℕ × Bool) (x : NodeL G k) : NodeL G k :=
  ((rotKL tab lt c (x.1.idxOf p) x).1.drop 2,
    capPayL tab c (Direct.mate p) [] ((rotKL tab lt c (x.1.idxOf p) x).1.drop 2) (rotKL tab lt c (x.1.idxOf p) x).2)

/-- **One step of the greedy elimination**: a fusion along the first ribbon between two nodes, otherwise a cap of the
first ribbon with adjacent ends at one node, otherwise nothing. -/
def elimStepL (nodes : List (NodeL G k)) : List (NodeL G k) :=
  match fuseSplit nodes with
  | some (p, x, y, rest) => fuseL tab lt c p x y :: rest
  | none =>
    match capSplit nodes with
    | some (p, x, rest) => capLoopL tab lt c p x :: rest
    | none => nodes

/-- `n` steps of the elimination. -/
def eliminateL : ℕ → List (NodeL G k) → List (NodeL G k)
  | 0, nodes => nodes
  | n + 1, nodes => eliminateL n (elimStepL tab lt c nodes)

/-- **The juxtaposition of the remaining nodes.** -/
def closeL : List (NodeL G k) → NodeL G k
  | [] => ([], (.identity (addrsL tab c).e₀, none, none, 1))
  | x :: xs => (x.1 ++ (closeL xs).1, tensorPayL tab lt c x.2 (closeL xs).2)

/-- Rotating a node with ledgers rotates its row. -/
theorem rotKL_fst : ∀ (n : ℕ) (x : NodeL G k), (rotKL tab lt c n x).1 = x.1.rotate n
  | 0, x => by simp [rotKL]
  | _ + 1, ([], q) => by simp [rotKL]
  | n + 1, (p :: row, q) => by
    rw [rotKL, rotKL_fst n, List.rotate_cons_succ]

end Mirror

/-! ## The payload of the fusion a payload with a ledger stands for -/

section ToNF

variable {K : Type} [Field K] {G : Type} [CommGroup G] {k : ℕ} (val : ScalarLedger G k →* K)

/-- The payload of the fusion with the value of the ledger for the scale. -/
def toNF (q : PayL G k) : NFPay K := ⟨q.1, q.2.1, q.2.2.1, val q.2.2.2⟩

/-- A payload is represented by its normal form. -/
theorem payRep_toNF (q : PayL G k) : PayRep val q (toNF val q) := ⟨rfl, rfl, rfl, rfl⟩

/-- A represented payload is the normal form. -/
theorem PayRep.eq_toNF {q : PayL G k} {pay : NFPay K} (h : PayRep val q pay) : pay = toNF val q := by
  cases pay with
  | mk map fb fa scale =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl

end ToNF

/-! ## The ports and the factors along the steps -/

section NodeOK

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A node of the fusion whose ports lie on the ribbons `es` and whose factors are of their shores.** -/
def FuseNodeOK (es : List ℕ) (x : List (ℕ × Bool) × NFPay K) : Prop :=
  (∀ q ∈ x.1, q.1 ∈ es) ∧ T.FactorOK true x.2.fb ∧ T.FactorOK false x.2.fa

variable {T} {X : T.FoldedExtraction} {F : FuseAddrs} {ws : WordProgram} {pa : ℕ × Bool → ℕ} {cross : List ℕ}
  {word : ℕ → Word} {es : List ℕ}

/-- Rotating a payload keeps the node admissible. -/
theorem FuseNodeOK.rotPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {p : ℕ × Bool}
    {row : List (ℕ × Bool)} {pay : NFPay K} (h : FuseNodeOK T es (p :: row, pay)) :
    FuseNodeOK T es (row ++ [p], X.rotPay F ws pa p row pay) := by
  obtain ⟨hr, hb, ha⟩ := h
  have hx : pa (p.1, !p.2) ∈ cross := pf.cross p.1 (hr p List.mem_cons_self) (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  refine ⟨fun q hq => ?_, X.factorOK_crossF hb oldX basedX, X.factorOK_crossF ha oldX basedX⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hr q (List.mem_cons_of_mem _ hq)
  · rw [List.mem_singleton.mp hq]; exact hr p List.mem_cons_self

/-- Iterated rotation keeps the node admissible. -/
theorem FuseNodeOK.rotKNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (n : ℕ) (x : List (ℕ × Bool) × NFPay K), FuseNodeOK T es x → FuseNodeOK T es (X.rotKNF F ws pa n x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | n + 1, (p :: row, pay), h => by
    rw [ReplayTable.FoldedExtraction.rotKNF]
    exact FuseNodeOK.rotKNF fits pf n _ (h.rotPay fits pf)

/-- The tensor of two admissible payloads has admissible factors. -/
theorem FuseNodeOK.tensorPay (fits : T.FuseFits X F ws cross) {r₁ r₂ : List (ℕ × Bool)} {pay₁ pay₂ : NFPay K}
    (h₁ : FuseNodeOK T es (r₁, pay₁)) (h₂ : FuseNodeOK T es (r₂, pay₂)) :
    T.FactorOK true (X.tensorPay F ws pay₁ pay₂).fb ∧ T.FactorOK false (X.tensorPay F ws pay₁ pay₂).fa := by
  have hfs : ReplayTable.FoldedExtraction.FactorsOK T
      [(pay₁.fb, true), (pay₁.fa, false), (pay₂.fb, true), (pay₂.fa, false)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h₁.2.1
    · exact h₁.2.2
    · exact h₂.2.1
    · exact h₂.2.2
  exact X.factorOK_vnormF fits _ hfs

/-- Fusing two admissible nodes gives an admissible node. -/
theorem FuseNodeOK.fuseNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) (p : ℕ × Bool)
    {x y : List (ℕ × Bool) × NFPay K} (hx : FuseNodeOK T es x) (hy : FuseNodeOK T es y) :
    FuseNodeOK T es (X.fuseNF F ws pa p x y) := by
  have hx' := hx.rotKNF fits pf (x.1.idxOf p) x
  have hy' := hy.rotKNF fits pf (y.1.idxOf (Direct.mate p) + 1) y
  have ht := FuseNodeOK.tensorPay (r₁ := (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1)
    (r₂ := (X.rotKNF F ws pa (x.1.idxOf p) x).1) fits hy' hx'
  refine ⟨fun q hq => ?_, ht.1, ht.2⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hy'.1 q (List.dropLast_subset _ hq)
  · exact hx'.1 q (List.tail_subset _ hq)

/-- Capping a loop keeps the node admissible. -/
theorem FuseNodeOK.capLoopNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) (p : ℕ × Bool)
    {x : List (ℕ × Bool) × NFPay K} (hx : FuseNodeOK T es x) :
    FuseNodeOK T es (X.capLoopNF F ws pa p x) := by
  have hx' := hx.rotKNF fits pf (x.1.idxOf p) x
  exact ⟨fun q hq => hx'.1 q (List.drop_subset _ _ hq), hx'.2.1, hx'.2.2⟩

/-- An elimination step keeps the nodes admissible. -/
theorem FuseNodeOK.elimStepNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    {nodes : List (List (ℕ × Bool) × NFPay K)} (h : ∀ x ∈ nodes, FuseNodeOK T es x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, FuseNodeOK T es x := by
  unfold ReplayTable.FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact FuseNodeOK.fuseNF fits pf p (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact FuseNodeOK.capLoopNF fits pf p (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- Elimination keeps the nodes admissible. -/
theorem FuseNodeOK.eliminateNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) :
    ∀ (n : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, FuseNodeOK T es x) →
      ∀ x ∈ X.eliminateNF F ws pa n nodes, FuseNodeOK T es x
  | 0, _, h => h
  | n + 1, _, h => FuseNodeOK.eliminateNF fits pf n _ (FuseNodeOK.elimStepNF fits pf h)

/-- Closing admissible nodes gives an admissible node. -/
theorem FuseNodeOK.closeNF (fits : T.FuseFits X F ws cross) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, FuseNodeOK T es x) →
      FuseNodeOK T es (X.closeNF F ws nodes)
  | [], _ => ⟨fun q hq => absurd hq List.not_mem_nil, T.factorOK_none true, T.factorOK_none false⟩
  | x :: xs, h => by
    have ih := FuseNodeOK.closeNF fits xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have ht := FuseNodeOK.tensorPay (r₁ := x.1) (r₂ := (X.closeNF F ws xs).1) fits hx ih
    refine ⟨fun q hq => ?_, ht.1, ht.2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact hx.1 q hq
    · exact ih.1 q hq

end NodeOK

/-! ## The steps with ledgers are the steps of the fusion -/

section Loop

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {G : Type} [CommGroup G]
  {k : ℕ} (val : ScalarLedger G k →* K) {tab : FuseTables} {lt : ScaleLedgers G k} {c : FCtx} {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} {cross : List ℕ} {word : ℕ → Word} {es : List ℕ}

variable (X tab lt c F ws pa cross word es) in
/-- **The context reads the fusion, the ledgers its scales, and the ports of the disk fit.** -/
structure LoopEnv : Prop where
  env : EnvOK X tab c F ws pa cross
  fits : T.FuseFits X F ws cross
  pf : PortsFit ws cross pa word es
  hlt : lt.Correct X val

variable {val}

/-- Rotating a payload with ledgers agrees with rotating its normal form. -/
theorem LoopEnv.rotPayL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) {p : ℕ × Bool}
    {row : List (ℕ × Bool)} {q : PayL G k} (h : FuseNodeOK T es (p :: row, toNF val q)) :
    toNF val (rotPayL tab lt c p row q) = X.rotPay F ws pa p row (toNF val q) :=
  (L.env.rotPayL_rep val L.fits L.hlt (L.pf.cross p.1 (h.1 p List.mem_cons_self) (!p.2)) row (payRep_toNF val q)
    h.2.1 h.2.2).eq_toNF.symm

/-- Iterated rotation with ledgers agrees with iterated rotation of the normal form. -/
theorem LoopEnv.rotKL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) :
    ∀ (n : ℕ) (x : NodeL G k), FuseNodeOK T es (mapSnd (toNF val) x) →
      mapSnd (toNF val) (rotKL tab lt c n x) = X.rotKNF F ws pa n (mapSnd (toNF val) x)
  | 0, _, _ => rfl
  | _ + 1, ([], _), _ => rfl
  | n + 1, (p :: row, q), h => by
    have h' : FuseNodeOK T es (row ++ [p], X.rotPay F ws pa p row (toNF val q)) := h.rotPay L.fits L.pf
    have e := L.rotPayL_eq h
    show mapSnd (toNF val) (rotKL tab lt c n (row ++ [p], rotPayL tab lt c p row q)) =
      X.rotKNF F ws pa n (row ++ [p], X.rotPay F ws pa p row (toNF val q))
    rw [← e] at h' ⊢
    exact LoopEnv.rotKL_eq L n _ h'

/-- The tensor of payloads with ledgers agrees with the tensor of their normal forms. -/
theorem LoopEnv.tensorPayL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) {r₁ r₂ : List (ℕ × Bool)}
    {q₁ q₂ : PayL G k} (h₁ : FuseNodeOK T es (r₁, toNF val q₁)) (h₂ : FuseNodeOK T es (r₂, toNF val q₂)) :
    toNF val (tensorPayL tab lt c q₁ q₂) = X.tensorPay F ws (toNF val q₁) (toNF val q₂) :=
  (L.env.tensorPayL_rep val L.fits L.hlt (payRep_toNF val q₁) (payRep_toNF val q₂) h₁.2.1 h₁.2.2 h₂.2.1
    h₂.2.2).eq_toNF.symm

/-- Capping a payload with ledgers agrees with capping its normal form. -/
theorem LoopEnv.capPayL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) (q' : ℕ × Bool)
    (Lp R : List (ℕ × Bool)) (q : PayL G k) :
    toNF val (capPayL tab c q' Lp R q) = ReplayTable.FoldedExtraction.capNFPay F pa q' Lp R (toNF val q) :=
  (L.env.capPayL_rep val q' Lp R (payRep_toNF val q)).eq_toNF.symm

/-- Fusing nodes with ledgers agrees with fusing their normal forms. -/
theorem LoopEnv.fuseL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) (p : ℕ × Bool) {x y : NodeL G k}
    (hx : FuseNodeOK T es (mapSnd (toNF val) x)) (hy : FuseNodeOK T es (mapSnd (toNF val) y)) :
    mapSnd (toNF val) (fuseL tab lt c p x y) =
      X.fuseNF F ws pa p (mapSnd (toNF val) x) (mapSnd (toNF val) y) := by
  have ey := L.rotKL_eq (y.1.idxOf (Direct.mate p) + 1) y hy
  have ex := L.rotKL_eq (x.1.idxOf p) x hx
  have oky := hy.rotKNF L.fits L.pf (y.1.idxOf (Direct.mate p) + 1) _
  have okx := hx.rotKNF L.fits L.pf (x.1.idxOf p) _
  rw [← ey] at oky
  rw [← ex] at okx
  show _ = ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) (mapSnd (toNF val) y)).1.dropLast ++
      (X.rotKNF F ws pa (x.1.idxOf p) (mapSnd (toNF val) x)).1.tail,
    ReplayTable.FoldedExtraction.capNFPay F pa p
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) (mapSnd (toNF val) y)).1.dropLast
      (X.rotKNF F ws pa (x.1.idxOf p) (mapSnd (toNF val) x)).1.tail
      (X.tensorPay F ws (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) (mapSnd (toNF val) y)).2
        (X.rotKNF F ws pa (x.1.idxOf p) (mapSnd (toNF val) x)).2))
  rw [← ey, ← ex]
  unfold fuseL
  generalize rotKL tab lt c (y.1.idxOf (Direct.mate p) + 1) y = Y at oky ⊢
  generalize rotKL tab lt c (x.1.idxOf p) x = Z at okx ⊢
  obtain ⟨ry, qy⟩ := Y
  obtain ⟨rz, qz⟩ := Z
  simp only [mapSnd]
  rw [L.capPayL_eq, L.tensorPayL_eq oky okx]

/-- Capping a loop with ledgers agrees with capping the normal form. -/
theorem LoopEnv.capLoopL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) (p : ℕ × Bool) {x : NodeL G k}
    (hx : FuseNodeOK T es (mapSnd (toNF val) x)) :
    mapSnd (toNF val) (capLoopL tab lt c p x) = X.capLoopNF F ws pa p (mapSnd (toNF val) x) := by
  have ex := L.rotKL_eq (x.1.idxOf p) x hx
  show _ = ((X.rotKNF F ws pa (x.1.idxOf p) (mapSnd (toNF val) x)).1.drop 2,
    ReplayTable.FoldedExtraction.capNFPay F pa (Direct.mate p) []
      ((X.rotKNF F ws pa (x.1.idxOf p) (mapSnd (toNF val) x)).1.drop 2)
      (X.rotKNF F ws pa (x.1.idxOf p) (mapSnd (toNF val) x)).2)
  rw [← ex]
  unfold capLoopL
  generalize rotKL tab lt c (x.1.idxOf p) x = Z
  obtain ⟨rz, qz⟩ := Z
  simp only [mapSnd]
  rw [L.capPayL_eq]

/-- An elimination step with ledgers agrees with the elimination step on normal forms. -/
theorem LoopEnv.elimStepL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) {nodes : List (NodeL G k)}
    (h : ∀ x ∈ nodes.map (mapSnd (toNF val)), FuseNodeOK T es x) :
    (elimStepL tab lt c nodes).map (mapSnd (toNF val)) = X.elimStepNF F ws pa (nodes.map (mapSnd (toNF val))) := by
  have h' : ∀ x ∈ nodes, FuseNodeOK T es (mapSnd (toNF val) x) := fun x hx => h _ (List.mem_map_of_mem hx)
  unfold elimStepL ReplayTable.FoldedExtraction.elimStepNF
  rw [fuseSplit_mapSnd]
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    simp only [Option.map_some, List.map_cons]
    rw [L.fuseL_eq p (h' x (perm.symm.subset List.mem_cons_self))
      (h' y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))]
  | none =>
    simp only [Option.map_none]
    rw [capSplit_mapSnd]
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, -, -⟩ := capSplit_spec hc
      simp only [Option.map_some, List.map_cons]
      rw [L.capLoopL_eq p (h' x (perm.symm.subset List.mem_cons_self))]
    | none => rfl

/-- Elimination with ledgers agrees with elimination on normal forms. -/
theorem LoopEnv.eliminateL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) :
    ∀ (n : ℕ) (nodes : List (NodeL G k)), (∀ x ∈ nodes.map (mapSnd (toNF val)), FuseNodeOK T es x) →
      (eliminateL tab lt c n nodes).map (mapSnd (toNF val)) =
        X.eliminateNF F ws pa n (nodes.map (mapSnd (toNF val)))
  | 0, _, _ => rfl
  | n + 1, nodes, h => by
    have e := L.elimStepL_eq h
    have h' := FuseNodeOK.elimStepNF L.fits L.pf h
    rw [← e] at h'
    show (eliminateL tab lt c n (elimStepL tab lt c nodes)).map (mapSnd (toNF val)) =
      X.eliminateNF F ws pa n (X.elimStepNF F ws pa (nodes.map (mapSnd (toNF val))))
    rw [← e]
    exact LoopEnv.eliminateL_eq L n _ h'

/-- Closing nodes with ledgers agrees with closing their normal forms. -/
theorem LoopEnv.closeL_eq (L : LoopEnv X val tab lt c F ws pa cross word es) :
    ∀ (nodes : List (NodeL G k)), (∀ x ∈ nodes.map (mapSnd (toNF val)), FuseNodeOK T es x) →
      mapSnd (toNF val) (closeL tab lt c nodes) = X.closeNF F ws (nodes.map (mapSnd (toNF val)))
  | [], _ => by
    show (([] : List (ℕ × Bool)), toNF val (.identity (addrsL tab c).e₀, none, none, 1)) =
      ([], ⟨.identity F.e₀, none, none, 1⟩)
    simp [toNF, addrsL, L.env.addrs]
  | x :: xs, h => by
    have hxs : ∀ y ∈ xs.map (mapSnd (toNF val)), FuseNodeOK T es y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have e := LoopEnv.closeL_eq L xs hxs
    have hx : FuseNodeOK T es (mapSnd (toNF val) x) := h _ List.mem_cons_self
    have ok := FuseNodeOK.closeNF L.fits _ hxs
    rw [← e] at ok
    show (x.1 ++ (closeL tab lt c xs).1, toNF val (tensorPayL tab lt c x.2 (closeL tab lt c xs).2)) =
      (x.1 ++ (X.closeNF F ws (xs.map (mapSnd (toNF val)))).1,
        X.tensorPay F ws (toNF val x.2) (X.closeNF F ws (xs.map (mapSnd (toNF val)))).2)
    rw [← e]
    obtain ⟨rx, qx⟩ := x
    generalize closeL tab lt c xs = Y at ok ⊢
    obtain ⟨ry, qy⟩ := Y
    simp only [mapSnd]
    rw [L.tensorPayL_eq hx ok]

end Loop

end SymPlGH.Record.Direct.CoreProg
