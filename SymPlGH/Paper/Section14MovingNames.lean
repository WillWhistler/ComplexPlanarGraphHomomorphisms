module

public import SymPlGH.Evaluation.Odd.Record.TwistSortFrame
public import SymPlGH.Problem.Record.RecordProductFrame

/-!
# Moving a name commutes with the operation (Section 14.10)

Section 14.10 of the paper restricts the list of every leaf to its permitted lists and shows that the
permitted lists, and their graphs on the numbers of a wire, are supports, hence preserved by the operation
`φ` of finite type. Lemma 14.54 draws five consequences, (M1) to (M5). They use
nothing about the diagrams beyond three preserved relations, and this file proves them in that generality,
then reads them at the action graphs of the library (`ActionGraphRel`).

The abstract setting: numbers `N` written in a label set `D` by an injective `enc`; lists `P`, each written
as a tuple of values `B g : Fin m → D` (injective in `g`) and acting on the numbers by a permutation `act g`;
a set `G` of lists (the permitted lists of one leaf); wires `W`, `W'` (sets of numbers), the lists carrying
`W` onto `W'`. The three relations:

* `ListRel B G`: the tuples of the lists of `G`;
* `WireRel enc W`: the numbers of a wire, on one place;
* `graphRel B enc act G W`: the triples `(g, x, g x)` with `g ∈ G` and `x ∈ W`.

Statements:

* (M1) `movingNames_M1_preserved`, `movingNames_M1_frame`: a product of preserved sets is preserved, and a
  frame (witness set) of the product is the product of frames; a set is a frame of itself
  (`malTsevFrame_self`);
* (M2) `movingNames_M2_permitted`, `movingNames_M2`, `movingNames_M2_inv`: the place-by-place combination of
  three permitted lists is a permitted list `g`, and `g (φ(x₁, x₂, x₃)) = φ(g₁ x₁, g₂ x₂, g₃ x₃)`, also for the
  inverses;
* (M3) `MovesWire`, `MovesWire.comp`, `MovesWire.chain`, `movingNames_M3`: products of lists and inverses,
  read value by value, commute with `φ`;
* (M4) `movingNames_M4_list`, `movingNames_M4_inv`, `movingNames_M4`: every product of permitted lists and
  their inverses commutes with `φ` on the numbers of one wire;
* (M5) `movingNames_M5`: two permitted lists of one leaf that agree at one number of a wire agree on that wire.

At the action graphs of the library (`ActionGraphRel`, the lists acting by `twSlotList`, the wire the slots of
one sort): `actionGraphRel_eq_graphRel`, `permitted_combine_slot`, `permitted_eq_on_sort`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open SymPlGH

/-! ## The three relations -/

section Relations

variable {D N P : Type*} {m : ℕ}

/-- The tuples of the lists of a set `G`, each list written as the tuple of its values. -/
def ListRel (B : P → Fin m → D) (G : Set P) : (Fin m → D) → Prop :=
  fun t => ∃ g ∈ G, t = B g

/-- The numbers of a wire `W`, each on one place. -/
def WireRel (enc : N → D) (W : Set N) : (Fin 1 → D) → Prop :=
  fun t => ∃ x ∈ W, t = ![enc x]

/-- **The graph of a set of lists on a wire**: the list, a number `x` of the wire and its image `g x`. -/
def graphRel (B : P → Fin m → D) (enc : N → D) (act : P → Equiv.Perm N) (G : Set P) (W : Set N) :
    (Fin (m + 2) → D) → Prop :=
  fun u => ∃ g ∈ G, ∃ x ∈ W, u = Fin.append (B g) ![enc x, enc (act g x)]

end Relations

/-! ## Mal'tsev operations -/

/-- A Mal'tsev operation is idempotent: `φ(a, a, a) = a`. -/
theorem malTsev_idem {D : Type*} {op : D → D → D → D} (hmal : IsMalTsev op) (a : D) : op a a a = a :=
  hmal.1 a a

/-! ## (M1): products of preserved sets and their witness sets -/

section M1

variable {D : Type*} {n k : ℕ}

/-- **(M1), preservation**: the product of two preserved sets, on consecutive places, is preserved. -/
theorem movingNames_M1_preserved {op : D → D → D → D} {left : (Fin n → D) → Prop} {right : (Fin k → D) → Prop}
    (hl : PreservesRelation op left) (hr : PreservesRelation op right) :
    PreservesRelation op (SymPlGH.Record.AppendRecordRelation left right) :=
  SymPlGH.Record.appendRecordRelation_preserves hl hr

/-- **A set is a witness set of itself.** -/
theorem malTsevFrame_self (rel : (Fin n → D) → Prop) : SymPlGH.Core.MalTsevFrame rel rel :=
  ⟨fun _ h => h, fun t h => ⟨t, h⟩, fun _ a b ha hb hab => ⟨a, b, ha, hb, rfl, rfl, hab⟩⟩

/-- **(M1), witness sets**: the product of witness sets of two sets is a witness set of their product. -/
theorem movingNames_M1_frame {left leftFrame : (Fin n → D) → Prop} {right rightFrame : (Fin k → D) → Prop}
    (hl : SymPlGH.Core.MalTsevFrame left leftFrame) (hr : SymPlGH.Core.MalTsevFrame right rightFrame) :
    SymPlGH.Core.MalTsevFrame (SymPlGH.Record.AppendRecordRelation left right)
      (SymPlGH.Record.AppendRecordRelation leftFrame rightFrame) :=
  SymPlGH.Record.appendRecordRelation_isFrame hl hr

end M1

/-! ## The combination of three points of the graph -/

section Graph

variable {D N P : Type*} {m : ℕ} {op : D → D → D → D} {B : P → Fin m → D} {enc : N → D}
  {act : P → Equiv.Perm N} {G : Set P} {W : Set N}

/-- **The combination of three points of a preserved graph** is a point of the graph: a list `g ∈ G` whose
tuple is the combination of the three tuples, and a number `x` of the wire that is the combination of the three
numbers, whose image is the combination of the three images. -/
theorem graph_combine (hΓ : PreservesRelation op (graphRel B enc act G W)) {g₁ g₂ g₃ : P} (h₁ : g₁ ∈ G)
    (h₂ : g₂ ∈ G) (h₃ : g₃ ∈ G) {x₁ x₂ x₃ : N} (hx₁ : x₁ ∈ W) (hx₂ : x₂ ∈ W) (hx₃ : x₃ ∈ W) :
    ∃ g ∈ G, ∃ x ∈ W, (∀ p, B g p = op (B g₁ p) (B g₂ p) (B g₃ p)) ∧
      enc x = op (enc x₁) (enc x₂) (enc x₃) ∧
      enc (act g x) = op (enc (act g₁ x₁)) (enc (act g₂ x₂)) (enc (act g₃ x₃)) := by
  obtain ⟨g, hg, x, hx, e⟩ := hΓ _ _ _ ⟨g₁, h₁, x₁, hx₁, rfl⟩ ⟨g₂, h₂, x₂, hx₂, rfl⟩ ⟨g₃, h₃, x₃, hx₃, rfl⟩
  refine ⟨g, hg, x, hx, fun p => ?_, ?_, ?_⟩
  · have h' := congrFun e (Fin.castAdd 2 p)
    simp only [Fin.append_left] at h'
    exact h'.symm
  · have h' := congrFun e (Fin.natAdd m 0)
    simp only [Fin.append_right, Matrix.cons_val_zero] at h'
    exact h'.symm
  · have h' := congrFun e (Fin.natAdd m 1)
    simp only [Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h'
    exact h'.symm

end Graph

/-! ## (M2): the combination of three permitted lists -/

section M2

variable {D N P : Type*} {m : ℕ} {op : D → D → D → D} {B : P → Fin m → D} {enc : N → D}
  {act : P → Equiv.Perm N} {G : Set P} {W W' : Set N}

/-- **(M2), first assertion**: the place-by-place combination of three permitted lists is permitted, when the
permitted lists are a preserved set. -/
theorem movingNames_M2_permitted (hS : PreservesRelation op (ListRel B G)) {g₁ g₂ g₃ : P} (h₁ : g₁ ∈ G)
    (h₂ : g₂ ∈ G) (h₃ : g₃ ∈ G) : ∃ g ∈ G, ∀ p, B g p = op (B g₁ p) (B g₂ p) (B g₃ p) := by
  obtain ⟨g, hg, e⟩ := hS _ _ _ ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩ ⟨g₃, h₃, rfl⟩
  exact ⟨g, hg, fun p => (congrFun e p).symm⟩

/-- **(M2), the identity**: if `g ∈ G` has the combined tuple of `g₁, g₂, g₃ ∈ G` and the graph on the wire
`W` is preserved, then `g (φ(x₁, x₂, x₃)) = φ(g₁ x₁, g₂ x₂, g₃ x₃)` for numbers of `W`. -/
theorem movingNames_M2 (hB : Function.Injective B) (henc : Function.Injective enc)
    (hΓ : PreservesRelation op (graphRel B enc act G W)) {g₁ g₂ g₃ g : P} (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G)
    (h₃ : g₃ ∈ G) (hcomb : ∀ p, B g p = op (B g₁ p) (B g₂ p) (B g₃ p)) {x₁ x₂ x₃ x : N} (hx₁ : x₁ ∈ W)
    (hx₂ : x₂ ∈ W) (hx₃ : x₃ ∈ W) (hx : enc x = op (enc x₁) (enc x₂) (enc x₃)) :
    enc (act g x) = op (enc (act g₁ x₁)) (enc (act g₂ x₂)) (enc (act g₃ x₃)) := by
  obtain ⟨g', -, x', -, hb, hx', himg⟩ := graph_combine hΓ h₁ h₂ h₃ hx₁ hx₂ hx₃
  have hg : g' = g := hB (funext fun p => (hb p).trans (hcomb p).symm)
  have hxx : x' = x := henc (hx'.trans hx.symm)
  rw [hg, hxx] at himg
  exact himg

/-- **(M2), for the inverses**: with the lists carrying `W` onto `W'` and the wire `W` preserved, the inverse
of the combined list carries the combination of three numbers of `W'` to the combination of their preimages. -/
theorem movingNames_M2_inv (hB : Function.Injective B) (henc : Function.Injective enc)
    (hΓ : PreservesRelation op (graphRel B enc act G W)) (hW : PreservesRelation op (WireRel enc W))
    (hWW' : ∀ g ∈ G, ∀ x, act g x ∈ W' ↔ x ∈ W) {g₁ g₂ g₃ g : P} (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G) (h₃ : g₃ ∈ G)
    (hcomb : ∀ p, B g p = op (B g₁ p) (B g₂ p) (B g₃ p)) {y₁ y₂ y₃ y : N} (hy₁ : y₁ ∈ W')
    (hy₂ : y₂ ∈ W') (hy₃ : y₃ ∈ W') (hyc : enc y = op (enc y₁) (enc y₂) (enc y₃)) :
    enc ((act g).symm y) =
      op (enc ((act g₁).symm y₁)) (enc ((act g₂).symm y₂)) (enc ((act g₃).symm y₃)) := by
  have mem : ∀ g' ∈ G, ∀ y' ∈ W', (act g').symm y' ∈ W := fun g' hg' y' hy' =>
    (hWW' g' hg' _).mp (by rw [Equiv.apply_symm_apply]; exact hy')
  obtain ⟨x, hx, e⟩ := hW _ _ _ ⟨_, mem g₁ h₁ y₁ hy₁, rfl⟩ ⟨_, mem g₂ h₂ y₂ hy₂, rfl⟩
    ⟨_, mem g₃ h₃ y₃ hy₃, rfl⟩
  have hxc : enc x = op (enc ((act g₁).symm y₁)) (enc ((act g₂).symm y₂)) (enc ((act g₃).symm y₃)) := by
    have h' := congrFun e 0
    simp only [Matrix.cons_val_zero] at h'
    exact h'.symm
  have key := movingNames_M2 hB henc hΓ h₁ h₂ h₃ hcomb (mem g₁ h₁ y₁ hy₁) (mem g₂ h₂ y₂ hy₂)
    (mem g₃ h₃ y₃ hy₃) hxc
  simp only [Equiv.apply_symm_apply] at key
  have hgx : act g x = y := henc (key.trans hyc.symm)
  rw [← hgx, Equiv.symm_apply_apply]
  exact hxc

end M2

/-! ## (M3): products of lists, read value by value -/

section M3

variable {D N : Type*} (op : D → D → D → D) (enc : N → D)

/-- **Four maps move a wire compatibly with the operation**: the maps `a₁, a₂, a₃, a` (the values of one
product of lists at three points and at their combination) carry the numbers of `W` into `W'`, and
`a (φ(x₁, x₂, x₃)) = φ(a₁ x₁, a₂ x₂, a₃ x₃)` for numbers of `W`. -/
structure MovesWire (W W' : Set N) (a₁ a₂ a₃ a : N → N) : Prop where
  maps₁ : ∀ x ∈ W, a₁ x ∈ W'
  maps₂ : ∀ x ∈ W, a₂ x ∈ W'
  maps₃ : ∀ x ∈ W, a₃ x ∈ W'
  maps : ∀ x ∈ W, a x ∈ W'
  comm : ∀ x₁ ∈ W, ∀ x₂ ∈ W, ∀ x₃ ∈ W, ∀ x ∈ W, enc x = op (enc x₁) (enc x₂) (enc x₃) →
    enc (a x) = op (enc (a₁ x₁)) (enc (a₂ x₂)) (enc (a₃ x₃))

variable {op enc}

/-- The identity moves every wire. -/
theorem MovesWire.id (W : Set N) : MovesWire op enc W W id id id id :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ _ _ _ _ _ h => h⟩

/-- **Moves compose**: a product of two factors that move consecutive wires moves the first wire to the
last. -/
theorem MovesWire.comp {W W' W'' : Set N} {a₁ a₂ a₃ a b₁ b₂ b₃ b : N → N}
    (ha : MovesWire op enc W W' a₁ a₂ a₃ a) (hb : MovesWire op enc W' W'' b₁ b₂ b₃ b) :
    MovesWire op enc W W'' (b₁ ∘ a₁) (b₂ ∘ a₂) (b₃ ∘ a₃) (b ∘ a) where
  maps₁ x hx := hb.maps₁ _ (ha.maps₁ x hx)
  maps₂ x hx := hb.maps₂ _ (ha.maps₂ x hx)
  maps₃ x hx := hb.maps₃ _ (ha.maps₃ x hx)
  maps x hx := hb.maps _ (ha.maps x hx)
  comm x₁ h₁ x₂ h₂ x₃ h₃ x hx e :=
    hb.comm _ (ha.maps₁ x₁ h₁) _ (ha.maps₂ x₂ h₂) _ (ha.maps₃ x₃ h₃) _ (ha.maps x hx)
      (ha.comm x₁ h₁ x₂ h₂ x₃ h₃ x hx e)

/-- The product of `r` factors applied in order, the factor `0` first. -/
def chain : (r : ℕ) → (Fin r → N → N) → N → N
  | 0, _ => fun x => x
  | r + 1, f => chain r (fun j => f j.succ) ∘ f 0

/-- **(M3), products**: a product of factors each of which moves its wire to the next one moves the first wire
to the last; the values of the product at three points and at their combination commute with `φ`. -/
theorem MovesWire.chain : ∀ (r : ℕ) (w : Fin (r + 1) → Set N) (f₁ f₂ f₃ f : Fin r → N → N),
    (∀ j, MovesWire op enc (w j.castSucc) (w j.succ) (f₁ j) (f₂ j) (f₃ j) (f j)) →
    MovesWire op enc (w 0) (w (Fin.last r)) (SymPlGH.Paper.MovingNames.chain r f₁)
      (SymPlGH.Paper.MovingNames.chain r f₂) (SymPlGH.Paper.MovingNames.chain r f₃)
      (SymPlGH.Paper.MovingNames.chain r f)
  | 0, w, _, _, _, _, _ => MovesWire.id (w 0)
  | r + 1, w, f₁, f₂, f₃, f, h => by
      have h0 := h 0
      have hrest := MovesWire.chain r (fun j => w j.succ) (fun j => f₁ j.succ) (fun j => f₂ j.succ)
        (fun j => f₃ j.succ) (fun j => f j.succ) (fun j => by
          have := h j.succ
          simpa only [Fin.succ_castSucc] using this)
      exact h0.comp hrest

/-- **(M3)**: the map `q(z) = w(z)(x(z))`, for a product `w` that moves the wire of `x`, commutes with `φ`: at
three points with numbers `x₁, x₂, x₃` and at their combination, which carries the combined number `x`,
`q = φ(q₁, q₂, q₃)`. A fixed number is the case `x₁ = x₂ = x₃ = x` (`malTsev_idem`). -/
theorem movingNames_M3 {W W' : Set N} {a₁ a₂ a₃ a : N → N} (h : MovesWire op enc W W' a₁ a₂ a₃ a)
    {x₁ x₂ x₃ x : N} (h₁ : x₁ ∈ W) (h₂ : x₂ ∈ W) (h₃ : x₃ ∈ W) (hx : x ∈ W)
    (e : enc x = op (enc x₁) (enc x₂) (enc x₃)) :
    enc (a x) = op (enc (a₁ x₁)) (enc (a₂ x₂)) (enc (a₃ x₃)) :=
  h.comm x₁ h₁ x₂ h₂ x₃ h₃ x hx e

end M3

/-! ## (M2) and (M4) as moves -/

section M4

variable {D N P : Type*} {m : ℕ} {op : D → D → D → D} {B : P → Fin m → D} {enc : N → D}
  {act : P → Equiv.Perm N} {G : Set P} {W W' : Set N}

/-- **(M2) as a move**: three permitted lists and their combination move the wire `W` to `W'`. -/
theorem movesWire_list (hB : Function.Injective B) (henc : Function.Injective enc)
    (hΓ : PreservesRelation op (graphRel B enc act G W)) (hWW' : ∀ g ∈ G, ∀ x, act g x ∈ W' ↔ x ∈ W)
    {g₁ g₂ g₃ g : P} (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G) (h₃ : g₃ ∈ G) (hg : g ∈ G)
    (hcomb : ∀ p, B g p = op (B g₁ p) (B g₂ p) (B g₃ p)) :
    MovesWire op enc W W' (act g₁) (act g₂) (act g₃) (act g) where
  maps₁ x hx := (hWW' g₁ h₁ x).mpr hx
  maps₂ x hx := (hWW' g₂ h₂ x).mpr hx
  maps₃ x hx := (hWW' g₃ h₃ x).mpr hx
  maps x hx := (hWW' g hg x).mpr hx
  comm _ hx₁ _ hx₂ _ hx₃ _ _ e := movingNames_M2 hB henc hΓ h₁ h₂ h₃ hcomb hx₁ hx₂ hx₃ e

/-- **(M2) for the inverses, as a move**: the inverses move `W'` back to `W`. -/
theorem movesWire_inv (hB : Function.Injective B) (henc : Function.Injective enc)
    (hΓ : PreservesRelation op (graphRel B enc act G W)) (hW : PreservesRelation op (WireRel enc W))
    (hWW' : ∀ g ∈ G, ∀ x, act g x ∈ W' ↔ x ∈ W) {g₁ g₂ g₃ g : P} (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G) (h₃ : g₃ ∈ G)
    (hg : g ∈ G) (hcomb : ∀ p, B g p = op (B g₁ p) (B g₂ p) (B g₃ p)) :
    MovesWire op enc W' W (act g₁).symm (act g₂).symm (act g₃).symm (act g).symm where
  maps₁ y hy := (hWW' g₁ h₁ _).mp (by rw [Equiv.apply_symm_apply]; exact hy)
  maps₂ y hy := (hWW' g₂ h₂ _).mp (by rw [Equiv.apply_symm_apply]; exact hy)
  maps₃ y hy := (hWW' g₃ h₃ _).mp (by rw [Equiv.apply_symm_apply]; exact hy)
  maps y hy := (hWW' g hg _).mp (by rw [Equiv.apply_symm_apply]; exact hy)
  comm _ hy₁ _ hy₂ _ hy₃ _ _ e := movingNames_M2_inv hB henc hΓ hW hWW' h₁ h₂ h₃ hcomb hy₁ hy₂ hy₃ e

/-- **(M4), one list**: a permitted list commutes with `φ` on the numbers of the wire:
`g (φ(x₁, x₂, x₃)) = φ(g x₁, g x₂, g x₃)`. -/
theorem movingNames_M4_list (hmal : IsMalTsev op) (hB : Function.Injective B) (henc : Function.Injective enc)
    (hΓ : PreservesRelation op (graphRel B enc act G W)) (hWW' : ∀ g ∈ G, ∀ x, act g x ∈ W' ↔ x ∈ W)
    {g : P} (hg : g ∈ G) : MovesWire op enc W W' (act g) (act g) (act g) (act g) :=
  movesWire_list hB henc hΓ hWW' hg hg hg hg fun p => (malTsev_idem hmal (B g p)).symm

/-- **(M4), the inverse of one list**: the inverse of a permitted list commutes with `φ` on the numbers of the
image wire. -/
theorem movingNames_M4_inv (hmal : IsMalTsev op) (hB : Function.Injective B) (henc : Function.Injective enc)
    (hΓ : PreservesRelation op (graphRel B enc act G W)) (hW : PreservesRelation op (WireRel enc W))
    (hWW' : ∀ g ∈ G, ∀ x, act g x ∈ W' ↔ x ∈ W) {g : P} (hg : g ∈ G) :
    MovesWire op enc W' W (act g).symm (act g).symm (act g).symm (act g).symm :=
  movesWire_inv hB henc hΓ hW hWW' hg hg hg hg fun p => (malTsev_idem hmal (B g p)).symm

/-- **(M4)**: a product of `r` factors, each a map that commutes with `φ` from its wire to the next (a permitted
list or the inverse of one, `movingNames_M4_list`, `movingNames_M4_inv`), commutes with `φ` on the numbers of
the first wire: `a (φ(x₁, x₂, x₃)) = φ(a x₁, a x₂, a x₃)`. -/
theorem movingNames_M4 (r : ℕ) (w : Fin (r + 1) → Set N) (f : Fin r → N → N)
    (h : ∀ j, MovesWire op enc (w j.castSucc) (w j.succ) (f j) (f j) (f j) (f j)) {x₁ x₂ x₃ x : N}
    (h₁ : x₁ ∈ w 0) (h₂ : x₂ ∈ w 0) (h₃ : x₃ ∈ w 0) (hx : x ∈ w 0) (e : enc x = op (enc x₁) (enc x₂) (enc x₃)) :
    enc (chain r f x) = op (enc (chain r f x₁)) (enc (chain r f x₂)) (enc (chain r f x₃)) :=
  movingNames_M3 (MovesWire.chain r w f f f f h) h₁ h₂ h₃ hx e

end M4

/-! ## (M5): agreement at one number -/

section M5

variable {D N P : Type*} {m : ℕ} {op : D → D → D → D} {B : P → Fin m → D} {enc : N → D}
  {act : P → Equiv.Perm N} {G : Set P} {W : Set N}

/-- **(M5)**: two permitted lists that agree at one number of a wire agree at every number of that wire, when
the graph on the wire is preserved by a Mal'tsev operation. The combination of the points `(h, a, h a)`,
`(g, a, g a)` and `(g, b, g b)` is `(h, b, g b)`. -/
theorem movingNames_M5 (hmal : IsMalTsev op) (hB : Function.Injective B) (henc : Function.Injective enc)
    (hΓ : PreservesRelation op (graphRel B enc act G W)) {g h : P} (hg : g ∈ G) (hh : h ∈ G) {a : N}
    (ha : a ∈ W) (hagree : act g a = act h a) {b : N} (hb : b ∈ W) : act g b = act h b := by
  obtain ⟨g', -, x, -, hbl, hx, himg⟩ := graph_combine hΓ hh hg hg ha ha hb
  have hg' : g' = h := hB (funext fun p => by rw [hbl p, hmal.2])
  have hxb : x = b := henc (by rw [hx, hmal.1])
  rw [hg', hxb, ← hagree, hmal.1] at himg
  exact (henc himg).symm

end M5

/-! ## At the action graphs of the library -/

section Record

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) {H : Type}
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (G : Set R.Perms) (t : H) (s : R.sorts)

/-- The global number of a slot, as a label. -/
def slotLabel (x : Σ s, Fin (R.slots s)) : Fin q := Fin.castLE hq (R.globalSlot x)

theorem slotLabel_injective : Function.Injective (slotLabel R hq) :=
  fun _ _ h => R.globalSlot_injective (Fin.castLE_injective hq h)

/-- The slots of one sort: the numbers of one wire. -/
def sortSlots : Set (Σ s, Fin (R.slots s)) := {x | x.1 = s}

/-- **The action graph of the library is the graph of the permitted lists on the slots of a sort**, the lists
written by their slot blocks and acting by their stored lists with the twist `t`. -/
theorem actionGraphRel_eq_graphRel :
    ActionGraphRel R hq τ G t s =
      graphRel (R.slotBlock hq) (slotLabel R hq) (fun g => twSlotList τ g t) G (sortSlots R s) := by
  funext u
  apply propext
  constructor
  · rintro ⟨g, hg, i, rfl⟩
    exact ⟨g, hg, ⟨s, i⟩, rfl, rfl⟩
  · rintro ⟨g, hg, ⟨s', i⟩, hs, rfl⟩
    change s' = s at hs
    subst hs
    exact ⟨g, hg, i, rfl⟩

variable {R hq τ G t s} {op : Fin q → Fin q → Fin q → Fin q}

/-- **(M2) at an action graph**: when the action graph of `G` at the sort `s` is preserved, a permitted list
`g` with the combined slot block of `g₁, g₂, g₃` carries the combination of three slots of `s` to the
combination of their images under the stored lists. -/
theorem permitted_combine_slot (hA : PreservesRelation op (ActionGraphRel R hq τ G t s)) {g₁ g₂ g₃ g : R.Perms}
    (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G) (h₃ : g₃ ∈ G)
    (hcomb : ∀ p, R.slotBlock hq g p = op (R.slotBlock hq g₁ p) (R.slotBlock hq g₂ p) (R.slotBlock hq g₃ p))
    (i₁ i₂ i₃ i : Fin (R.slots s))
    (hi : slotLabel R hq ⟨s, i⟩ = op (slotLabel R hq ⟨s, i₁⟩) (slotLabel R hq ⟨s, i₂⟩) (slotLabel R hq ⟨s, i₃⟩)) :
    slotLabel R hq (twSlotList τ g t ⟨s, i⟩) =
      op (slotLabel R hq (twSlotList τ g₁ t ⟨s, i₁⟩)) (slotLabel R hq (twSlotList τ g₂ t ⟨s, i₂⟩))
        (slotLabel R hq (twSlotList τ g₃ t ⟨s, i₃⟩)) := by
  rw [actionGraphRel_eq_graphRel] at hA
  exact movingNames_M2 (R.slotBlock_injective hq) (slotLabel_injective R hq) hA h₁ h₂ h₃ hcomb
    (x₁ := ⟨s, i₁⟩) (x₂ := ⟨s, i₂⟩) (x₃ := ⟨s, i₃⟩) (x := ⟨s, i⟩) rfl rfl rfl hi

/-- **(M5) at an action graph**: two permitted lists whose stored lists agree at one slot of the sort `s`
agree at every slot of `s`, when the action graph at `s` is preserved by a Mal'tsev operation. -/
theorem permitted_eq_on_sort (hmal : IsMalTsev op) (hA : PreservesRelation op (ActionGraphRel R hq τ G t s))
    {g h : R.Perms} (hg : g ∈ G) (hh : h ∈ G) (a : Fin (R.slots s))
    (hagree : twSlotList τ g t ⟨s, a⟩ = twSlotList τ h t ⟨s, a⟩) (b : Fin (R.slots s)) :
    twSlotList τ g t ⟨s, b⟩ = twSlotList τ h t ⟨s, b⟩ := by
  rw [actionGraphRel_eq_graphRel] at hA
  exact movingNames_M5 hmal (R.slotBlock_injective hq) (slotLabel_injective R hq) hA hg hh
    (a := ⟨s, a⟩) rfl hagree (b := ⟨s, b⟩) rfl

end Record

end SymPlGH.Paper.MovingNames
