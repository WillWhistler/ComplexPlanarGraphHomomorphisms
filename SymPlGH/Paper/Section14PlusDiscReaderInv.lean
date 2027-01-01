module

public import SymPlGH.Paper.Section14PlusDiscNodeInvRoot
public import SymPlGH.Paper.Section14PlusDiscVarLoc
public import SymPlGH.Paper.Section14PlusDiscLetterPlace
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsUp

/-!
# The readers of the variables of `D⁺` under the letter map, node by node (Section 14.10, Lemma 14.47)

The letter map `Record.letterMapD'` of `D⁺` to the written-out disc of the root carries the reader of every variable of
`D⁺` on the letters `U` to the reader of a variable of the disc with the same key (`ReaderKeys`, the input of
`hvar_of_readerKeys`). The keys are those of the two texts as wholes (`kT`, `kD`); they are not a function of the text of
a node, so the invariant of a node is stated at the places of the node where the keys of the node stand: at a place of
the expansion of the node `i` in `D⁺` (leaf `o`, first variable `vbT`) whose variables carry the keys `envT i` of the node
and a place of one of its parts in the disc of the root (`Record.DLinkDisc`, `Record.DLinkBody`, `Record.DLinkPort`)
whose variables carry the keys of that part (`envD i`), the readers of the expansion of the node on `U` go to readers of
the disc with the same keys (`Record.ReaderInv`).

* `Record.readerKeys_of_readerInv`: the invariant of the root gives `ReaderKeys`;
* `Record.readerInv_of_step`: the invariants of all nodes standing in `D⁺`, from the step of one node;
* `Record.readerInv_of_none`: a node without parts has its invariant;
* `Record.readerStep_of_kinds`: the step of one node from the steps of each kind.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Whole

variable {n : ℕ} {S : CouponSignature n}

/-- **A part at a place takes at most the leaves of the whole**, and all of them only at the whole, at its first leaf
and first variable. -/
theorem PosAt.leafCount_le {c e : CExpr S} {o i vb : ℕ} (h : PosAt c e o i vb) :
    o + leafCount e ≤ leafCount c ∧ (leafCount e = leafCount c → o = 0 ∧ vb = 0) := by
  induction h with
  | refl => exact ⟨by omega, fun _ => ⟨rfl, rfl⟩⟩
  | @compL f g o i vb _ ih =>
      have := leafCount_pos g; simp only [leafCount] at ih
      exact ⟨by omega, fun h => by omega⟩
  | @compR f g o i vb _ ih =>
      have := leafCount_pos f; simp only [leafCount] at ih
      exact ⟨by omega, fun h => by omega⟩
  | @tens_l f g o i vb _ ih =>
      have := leafCount_pos g; simp only [leafCount] at ih
      exact ⟨by omega, fun h => by omega⟩
  | @tens_r f g o i vb _ ih =>
      have := leafCount_pos f; simp only [leafCount] at ih
      exact ⟨by omega, fun h => by omega⟩

/-- The whole at a place is at its first variable. -/
theorem PosAt.vb_self {c : CExpr S} {o i vb : ℕ} (h : PosAt c c o i vb) : vb = 0 :=
  (h.leafCount_le.2 rfl).2

end Whole

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)) (U : ℕ × ℕ → Prop)
  (Δr : Disc Letter (Section14Composite.Piece P)) (kT kD : List PlusVarKey) (envT : ℕ → List PlusVarKey)
  (envD : ℕ → KeyParts)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃

/-- **The keys of a list stand at a place**: from the index `vb` on, the list `k` reads the keys `ks`. -/
def KeysAt (k : List PlusVarKey) (vb : ℕ) (ks : List PlusVarKey) : Prop := ∀ m < ks.length, k[vb + m]? = ks[m]?

/-- **The T-slice**: the variables of the expansion of the node `i` from the first variable `vbT` on carry the keys
`envT i` of the node in the keys `kT` of `D⁺`. -/
def Record.TSlice (i vbT : ℕ) : Prop := KeysAt kT vbT (envT i)

/-- **The D-slice of a disc**: at the place of the disc `F` of the node `i` at the path `Pth` of the disc of the root, its
variables carry the keys of the disc of the node in the keys `kD` of the disc of the root. -/
def Record.DSliceDisc (i : ℕ) (Pth : List Step) (F : Disc Letter (Section14Composite.Piece P)) : Prop :=
  ∀ iD vbD, PosAt (𝐜𝐃) (flatten Cat r.program (F.term (𝐊))) (compressedBase (𝐜𝐃) Pth 0) iD vbD →
    KeysAt kD vbD (envD i).disc

/-- **The D-slice of a construction**: at the place of the segment `Bimg` (followed by `Bpost`) of the node `i` at the
path `Pth`, its variables carry the keys of the construction of the node. -/
def Record.DSliceBody (i : ℕ) (Pth : List Step) (Bimg Bpost : Body Letter (Section14Composite.Piece P)) : Prop :=
  ∀ iD vbD, PosAt (𝐜𝐃) (flatten Cat r.program ((Bimg.append Bpost).term (𝐊))) (compressedBase (𝐜𝐃) Pth 0) iD vbD →
    KeysAt kD vbD (envD i).body

/-- **The D-slice of a local tensor in a port**: at the place of the local tensor `t` of the node `i` at the path `Pth`,
its variables carry the keys of the port of the node. -/
def Record.DSlicePort (i : ℕ) (Pth : List Step) (t : Term Letter (Section14Composite.Piece P)) : Prop :=
  ∀ iD vbD, PosAt (𝐜𝐃) (flatten Cat r.program t) (compressedBase (𝐜𝐃) Pth 0) iD vbD → KeysAt kD vbD (envD i).port

/-- **The readers of the expansion of the node `i` at the leaf `o` and the first variable `vbT` go to readers of the
disc of the root with the same keys**, on the letters `U`. -/
def Record.ReaderGoal (i o vbT : ℕ) : Prop :=
  ∀ x v, U x → (x, v) ∈ varLetters (Record.xAt Cat K r i) vbT o →
    ∃ vD, (𝐌 x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ kD[vD]? = kT[v]?

/-- **The invariant of the disc of the node `i` standing at the leaf `o`**: at every place of its expansion in `D⁺`
carrying its keys and every place of its disc in the disc of the root carrying the keys of its disc, its readers go to
readers with the same keys. -/
def Record.ReaderInvDisc (i o : ℕ) : Prop :=
  ∀ iT vbT, PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT → Record.TSlice kT envT i vbT →
    ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      Record.DSliceDisc Cat r Δr kD envD i Pth F →
      Record.ReaderGoal Cat K r leg cands ext extMap U Δr kT kD i o vbT

/-- **The invariant of the construction (C1) of the node `i`**, at every place as a segment whose segment carries the
keys of the construction. -/
def Record.ReaderInvBody (i o : ℕ) : Prop :=
  ∀ iT vbT, PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT → Record.TSlice kT envT i vbT →
    ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      Record.DSliceBody Cat r Δr kD envD i Pth Bimg Bpost →
      Record.ReaderGoal Cat K r leg cands ext extMap U Δr kT kD i o vbT

/-- **The invariant of the local tensor in its port of the node `i`**. -/
def Record.ReaderInvPort (i o : ℕ) : Prop :=
  ∀ iT vbT, PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT → Record.TSlice kT envT i vbT →
    ∀ Pth t, Record.DLinkPort Cat K r leg cands ext Δr i o Pth t →
      Record.DSlicePort Cat r Δr kD envD i Pth t →
      Record.ReaderGoal Cat K r leg cands ext extMap U Δr kT kD i o vbT

/-- **The invariant of the node `i` standing at the leaf `o`**: of its disc, its construction and its local tensor in
its port. -/
def Record.ReaderInv (i o : ℕ) : Prop :=
  Record.ReaderInvDisc Cat K r leg cands ext extMap U Δr kT kD envT envD i o ∧
    Record.ReaderInvBody Cat K r leg cands ext extMap U Δr kT kD envT envD i o ∧
    Record.ReaderInvPort Cat K r leg cands ext extMap U Δr kT kD envT envD i o

variable {Cat K r leg cands ext extMap U Δr kT kD envT envD}

theorem keysAt_zero {k : List PlusVarKey} : KeysAt k 0 k := fun m _ => by rw [Nat.zero_add]

/-- **The root**: with the disc `Δr` of the root, the keys of the two texts being those of the root, the invariant of
the root gives `ReaderKeys`. -/
theorem Record.readerKeys_of_readerInv (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r) (hkT : envT r.rootNode = kT)
    (hkD : (envD r.rootNode).disc = kD)
    (hinv : Record.ReaderInvDisc Cat K r leg cands ext extMap U Δr kT kD envT envD r.rootNode 0) :
    ReaderKeys kT kD (Record.plusD Cat K r) (𝐜𝐃) (𝐌) U := by
  have hT : PosAt (Record.plusD Cat K r) (Record.xAt Cat K r r.rootNode) 0 0 0 := by rw [hx]; exact .refl
  have hL : Record.DLinkDisc Cat K r leg cands ext Δr r.rootNode 0 [] Δr id 𝐄 :=
    ⟨Δr, hΔ, .self, .refl _ _, fun e he => ⟨e, he, by simp, rfl, rfl⟩⟩
  have h := hinv 0 0 hT (show KeysAt kT 0 (envT r.rootNode) from hkT ▸ keysAt_zero) [] Δr id 𝐄 hL (fun iD vbD hp => by
    rw [PosAt.vb_self hp, hkD]
    exact keysAt_zero)
  intro x v hU hv
  exact h x v hU (by rw [hx]; exact hv)

/-- **The invariants of all nodes standing in `D⁺`**, from the step of one node given the invariants of the earlier
nodes standing in `D⁺`. -/
theorem Record.readerInv_of_step
    (hstep : ∀ i o, WrapNodeAt Cat K r i o →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' →
        Record.ReaderInv Cat K r leg cands ext extMap U Δr kT kD envT envD a o') →
      Record.ReaderInv Cat K r leg cands ext extMap U Δr kT kD envT envD i o) :
    ∀ i o, WrapNodeAt Cat K r i o → Record.ReaderInv Cat K r leg cands ext extMap U Δr kT kD envT envD i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih => exact fun o hw => hstep i o hw fun a ha o' hw' => ih a ha o' hw'

/-- **A node without parts** has its invariant. -/
theorem Record.readerInv_of_none {i o : ℕ} (h : Record.partsAt' Cat leg cands K r i = ⟨none, none, none⟩) :
    Record.ReaderInv Cat K r leg cands ext extMap U Δr kT kD envT envD i o := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ hl; obtain ⟨Δ, hΔ, -⟩ := hl; rw [h] at hΔ; cases hΔ
  · intro _ _ _ _ _ _ _ _ _ hl; obtain ⟨b, hb, -⟩ := hl; rw [h] at hb; cases hb
  · intro _ _ _ _ _ _ hl; obtain ⟨ht, -⟩ := hl; rw [h] at ht; cases ht

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝐑" => Record.ReaderInv Cat K r leg cands ext extMap U Δr kT kD envT envD

/-- **The step of one node, from the steps of each kind of node**: a transport has no parts; every other kind gives
the invariant of the node from the invariants of the earlier nodes. -/
theorem Record.readerStep_of_kinds
    (hfixed : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixed t s g) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hfixedMap : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixedMap t s g) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hcup : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.cup p) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hident : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.ident p) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hjuxt : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.juxt a b) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hmtensor : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mtensor a b) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hplaceCup : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hrotate : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotate a k) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hclose : ∀ i o a n p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.close a n p) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (happly : ∀ i o m a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.apply m a) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hscalar : ∀ i o c a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.scalar c a) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hdetached : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hmcomp : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mcomp a b) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hbend : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.bend a k) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o)
    (hrotMap : ∀ i o tR tL j k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotMap tR tL j k) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o) :
    ∀ i o, WrapNodeAt Cat K r i o → (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐑 a o') → 𝐑 i o := by
  intro i o hw ih
  by_cases hi : i < r.exprs.length
  · have he : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
    cases h : r.exprs[i] with
    | fixed t s g => exact hfixed i o t s g hw (h ▸ he) ih
    | fixedMap t s g => exact hfixedMap i o t s g hw (h ▸ he) ih
    | cup p => exact hcup i o p hw (h ▸ he) ih
    | ident p => exact hident i o p hw (h ▸ he) ih
    | juxt a b => exact hjuxt i o a b hw (h ▸ he) ih
    | mtensor a b => exact hmtensor i o a b hw (h ▸ he) ih
    | placeCup p a n => exact hplaceCup i o p a n hw (h ▸ he) ih
    | rotate a k => exact hrotate i o a k hw (h ▸ he) ih
    | close a n p => exact hclose i o a n p hw (h ▸ he) ih
    | apply m a => exact happly i o m a hw (h ▸ he) ih
    | scalar c a => exact hscalar i o c a hw (h ▸ he) ih
    | detached t w => exact hdetached i o t w hw (h ▸ he) ih
    | mcomp a b => exact hmcomp i o a b hw (h ▸ he) ih
    | bend a k => exact hbend i o a k hw (h ▸ he) ih
    | rotMap tR tL j k => exact hrotMap i o tR tL j k hw (h ▸ he) ih
    | transport p w inv =>
        refine Record.readerInv_of_none ?_
        rw [partsAt'_eq_env Cat leg cands K r i hi, h,
          nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
        rfl
  · exact Record.readerInv_of_none (partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi))

end SymPlGH.Paper.Section14Record
