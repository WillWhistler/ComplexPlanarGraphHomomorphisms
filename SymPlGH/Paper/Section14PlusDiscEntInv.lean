module

public import SymPlGH.Paper.Section14PlusDiscNodeInvRoot

/-!
# The typed letters of the images of the letters of `D⁺` (Section 14.10, Lemma 14.47)

The matching of the steps of `D⁺` in the written-out disc `c` of the root (`LetterStepSimOnS`) asks, besides the steps,
that every typed letter of a letter `x` of `D⁺` have a typed letter of the same sort at the image of `x` in `c`. The sort
of a typed letter depends on its lift, so this is a fact of the places of the parts.

A part `t` of `D⁺` standing at the leaf `o` and read at the right lift `l` has its **typed letters at their images**
(`Record.EntSim`) when every typed letter of a letter of `t` has a typed letter of the same sort at its image in `c`. This
fact is local to `D⁺`: it splits along composites and tensor products (`Record.entSim_comp`, `Record.entSim_tensor`).
The invariant of a node (`Record.EntInv`) is this fact for its expansion, at every place of the node in the disc of the
root where the two right lifts agree, as in the invariant of the simulation (`Record.NodeInv`). It follows, node by
node, from the facts of each kind of node (`Record.entStep_of_kinds`, `Record.entInv_of_step`), and at the root it is
the fact asked for (`Record.hent_of_entInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
  (inProgram outP : CExpr P.R.signature → H) (X : CompressedExpansion P.R.signature) (U : ℕ × ℕ → Prop)
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃

/-- **The typed letters of a part of `D⁺` at their images**: the part `t` standing at the leaf `o` and read at the right
lift `l`, every typed letter of a letter of `U` at a leaf of `t` has a typed letter of the same sort at the image of the
letter in the written-out disc of the root. -/
def Record.EntSim (t : CExpr P.R.signature) (o : ℕ) (l : H) : Prop :=
  ∀ x a, U x → LeafEntry T inProgram outP X (𝐖) l t o x a →
    ∃ a', LeafEntry T inProgram outP X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a

/-- **The invariant of the disc of the node `i` standing at the leaf `o`**: at every place of its expansion in `D⁺` and
every place of its disc in the disc of the root with the same right lift, the typed letters of its expansion are at
their images. -/
def Record.EntInvDisc (i o : ℕ) : Prop :=
  ∀ iT vbT lT, PosAtL outP 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
    ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∀ iD vbD lD, PosAtL outP 1 (𝐜𝐃) (flatten Cat r.program (F.term (𝐊))) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        lT = lD →
        Record.EntSim Cat K r leg cands ext extMap T inProgram outP X U Δr (Record.xAt Cat K r i) o lT

/-- **The invariant of the construction (C1) of the node `i` standing at the leaf `o`**: at every place of its
expansion in `D⁺` and every place of the construction as a segment of the disc of the root, the right lift of the
segment before the rest being that of the expansion, the typed letters of its expansion are at their images. -/
def Record.EntInvBody (i o : ℕ) : Prop :=
  ∀ iT vbT lT, PosAtL outP 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
    ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∀ iD vbD lD, PosAtL outP 1 (𝐜𝐃) (flatten Cat r.program ((Bimg.append Bpost).term (𝐊)))
          (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        lT = permLift (outP (flatten Cat r.program (Bpost.term (𝐊)))) lD →
        Record.EntSim Cat K r leg cands ext extMap T inProgram outP X U Δr (Record.xAt Cat K r i) o lT

/-- **The invariant of the local tensor in its port of the node `i` standing at the leaf `o`**: at every place of its
expansion in `D⁺` and every place of the local tensor in the disc of the root with the same right lift, the typed
letters of its expansion are at their images. -/
def Record.EntInvPort (i o : ℕ) : Prop :=
  ∀ iT vbT lT, PosAtL outP 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
    ∀ Pth t, Record.DLinkPort Cat K r leg cands ext Δr i o Pth t →
      ∀ iD vbD lD, PosAtL outP 1 (𝐜𝐃) (flatten Cat r.program t) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        lT = lD →
        Record.EntSim Cat K r leg cands ext extMap T inProgram outP X U Δr (Record.xAt Cat K r i) o lT

/-- **The invariant of the typed letters of the node `i` standing at the leaf `o`**: at its disc, its construction
(C1) and its local tensor in its port. -/
def Record.EntInv (i o : ℕ) : Prop :=
  Record.EntInvDisc Cat K r leg cands ext extMap T inProgram outP X U Δr i o ∧
    Record.EntInvBody Cat K r leg cands ext extMap T inProgram outP X U Δr i o ∧
    Record.EntInvPort Cat K r leg cands ext extMap T inProgram outP X U Δr i o

variable {Cat K r leg cands ext extMap T inProgram outP X U Δr}

local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T inProgram outP X U Δr

/-! ## The typed letters of a part along its composites and tensor products -/

theorem Record.entSim_comp {f g : CExpr P.R.signature} {o : ℕ} {l : H} (hf : 𝐄𝐒 f o l)
    (hg : 𝐄𝐒 g (o + leafCount f) l) : 𝐄𝐒 (.comp f g) o l := by
  intro x a hx ⟨e, he, k, hk⟩
  simp only [leafInfo, List.mem_append] at he
  rcases he with he | he
  · exact hf x a hx ⟨e, he, k, hk⟩
  · exact hg x a hx ⟨e, he, k, hk⟩

theorem Record.entSim_tensor {f g : CExpr P.R.signature} {o : ℕ} {l : H} (hf : 𝐄𝐒 f o (permLift (outP g) l))
    (hg : 𝐄𝐒 g (o + leafCount f) l) : 𝐄𝐒 (.tensor f g) o l := by
  intro x a hx ⟨e, he, k, hk⟩
  simp only [leafInfo, List.mem_append] at he
  rcases he with he | he
  · exact hf x a hx ⟨e, he, k, hk⟩
  · exact hg x a hx ⟨e, he, k, hk⟩

theorem Record.entSim_compL {f g : CExpr P.R.signature} {o : ℕ} {l : H} (h : 𝐄𝐒 (.comp f g) o l) : 𝐄𝐒 f o l :=
  fun x a hx ha => h x a hx (LeafEntry.mono (fun e he => by simp [leafInfo, he]) ha)

theorem Record.entSim_compR {f g : CExpr P.R.signature} {o : ℕ} {l : H} (h : 𝐄𝐒 (.comp f g) o l) :
    𝐄𝐒 g (o + leafCount f) l :=
  fun x a hx ha => h x a hx (LeafEntry.mono (fun e he => by simp [leafInfo, he]) ha)

theorem Record.entSim_tensL {f g : CExpr P.R.signature} {o : ℕ} {l : H} (h : 𝐄𝐒 (.tensor f g) o l) :
    𝐄𝐒 f o (permLift (outP g) l) :=
  fun x a hx ha => h x a hx (LeafEntry.mono (fun e he => by simp [leafInfo, he]) ha)

theorem Record.entSim_tensR {f g : CExpr P.R.signature} {o : ℕ} {l : H} (h : 𝐄𝐒 (.tensor f g) o l) :
    𝐄𝐒 g (o + leafCount f) l :=
  fun x a hx ha => h x a hx (LeafEntry.mono (fun e he => by simp [leafInfo, he]) ha)

/-- **A subterm of a part with its typed letters at their images** has them at its own place and right lift. -/
theorem Record.entSim_posAtL {c t : CExpr P.R.signature} {o oc i vb : ℕ} {l lc : H}
    (hp : PosAtL outP l c t o i vb lc) (h : 𝐄𝐒 c oc l) : 𝐄𝐒 t (oc + o) lc := by
  induction hp with
  | refl => simpa using h
  | compL _ ih => exact Record.entSim_compL ih
  | @compR f g o' i' vb' ρ' _ ih => simpa [Nat.add_assoc] using Record.entSim_compR ih
  | tens_l _ ih => exact Record.entSim_tensL ih
  | @tens_r f g o' i' vb' ρ' _ ih => simpa [Nat.add_assoc] using Record.entSim_tensR ih

/-! ## The invariants of the nodes -/

set_option quotPrecheck false
set_option hygiene false

local notation "𝐄𝐈" => Record.EntInv Cat K r leg cands ext extMap T inProgram outP X U Δr
/-- The invariants of the typed letters of the earlier nodes standing in `D⁺`. -/
local notation "𝐄𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐄𝐈 a o'

/-- **A node without parts** has its invariant (there is no place of any part). -/
theorem Record.entInv_of_none {i o : ℕ} (h : Record.partsAt' Cat leg cands K r i = ⟨none, none, none⟩) : 𝐄𝐈 i o := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ hl; obtain ⟨Δ, hΔ, -⟩ := hl; rw [h] at hΔ; cases hΔ
  · intro _ _ _ _ _ _ _ _ _ hl; obtain ⟨b, hb, -⟩ := hl; rw [h] at hb; cases hb
  · intro _ _ _ _ _ _ hl; obtain ⟨ht, -⟩ := hl; rw [h] at ht; cases ht

/-- **The invariants of all nodes standing in `D⁺`**, from the step of one node given the invariants of the earlier
nodes standing in `D⁺`. -/
theorem Record.entInv_of_step (hstep : ∀ i o, WrapNodeAt Cat K r i o → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o) :
    ∀ i o, WrapNodeAt Cat K r i o → 𝐄𝐈 i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih => exact fun o hw => hstep i o hw fun a ha o' hw' => ih a ha o' hw'

/-- **The step of one node, from the steps of each kind of node**: a transport has no parts; every other kind gives
the invariant of the node from the invariants of the earlier nodes. -/
theorem Record.entStep_of_kinds
    (hfixed : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixed t s g) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hfixedMap : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixedMap t s g) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hcup : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.cup p) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hident : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.ident p) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hjuxt : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.juxt a b) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hmtensor : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mtensor a b) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hplaceCup : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) → (𝐄𝐏𝐫𝐞 i) →
      𝐄𝐈 i o)
    (hrotate : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotate a k) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hclose : ∀ i o a n p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.close a n p) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (happly : ∀ i o m a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.apply m a) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hscalar : ∀ i o c a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.scalar c a) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hdetached : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hmcomp : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mcomp a b) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hbend : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.bend a k) → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o)
    (hrotMap : ∀ i o tR tL j k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotMap tR tL j k) → (𝐄𝐏𝐫𝐞 i) →
      𝐄𝐈 i o) :
    ∀ i o, WrapNodeAt Cat K r i o → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o := by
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
        refine Record.entInv_of_none ?_
        rw [partsAt'_eq_env Cat leg cands K r i hi, h,
          nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
        rfl
  · exact Record.entInv_of_none (partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi))

/-- **The typed letters of the images at the root**: with the disc `Δr` of the root, the invariant of the root gives
a typed letter of the same sort at the image of every letter of `U` in the written-out disc of the root. -/
theorem Record.hent_of_entInv (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r)
    (hinv : Record.EntInvDisc Cat K r leg cands ext extMap T inProgram outP X U Δr r.rootNode 0) :
    ∀ x a, U x → LeafEntry T inProgram outP X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T inProgram outP X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a := by
  have hT : PosAtL outP 1 (Record.plusD Cat K r) (Record.xAt Cat K r r.rootNode) 0 0 0 1 := by
    rw [hx]; exact .refl
  have hL : Record.DLinkDisc Cat K r leg cands ext Δr r.rootNode 0 [] Δr id
      (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1 :=
    ⟨Δr, hΔ, .self, .refl _ _, fun e he => ⟨e, he, by simp, rfl, rfl⟩⟩
  have h := hinv 0 0 1 hT [] Δr id _ hL 0 0 1 (by simpa [compressedBase] using PosAtL.refl) rfl
  rw [hx] at h
  exact h

/-- **The typed letters of the images at the root from the steps of the kinds of nodes.** -/
theorem Record.hent_of_entKinds (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r) (hw : WrapNodeAt Cat K r r.rootNode 0)
    (hstep : ∀ i o, WrapNodeAt Cat K r i o → (𝐄𝐏𝐫𝐞 i) → 𝐄𝐈 i o) :
    ∀ x a, U x → LeafEntry T inProgram outP X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T inProgram outP X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a :=
  Record.hent_of_entInv hΔ hx (Record.entInv_of_step hstep r.rootNode 0 hw).1

end SymPlGH.Paper.Section14Record
