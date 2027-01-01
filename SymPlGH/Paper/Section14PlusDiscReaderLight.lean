module

public import SymPlGH.Paper.Section14PlusDiscReaderInv
public import SymPlGH.Paper.Section14RecordPlusEvalSitesAlign

/-!
# The readers of the variables of `D⁺` at the nodes without readers of their own (Section 14.10, Lemma 14.47)

The invariant `Record.ReaderInv` of a node asks, at a place of its expansion carrying its keys and a place of one of its
parts carrying the keys of that part (a seat, `Record.ReaderSeat`), that its readers go to readers with the same keys.
A node whose expansion is built of the expansions of its children and of identities, cups and caps of ports (no
variables) has no reader of its own: its readers are those of its children, at their places with their keys, so its
invariant follows from those of its children once every seat of the node gives seats of its children.

* `Record.readerInv_of_goal`: the invariant from the readers at every seat;
* `Record.readerGoal_of_child`: the readers of a child standing in the expansion of a node, with its keys inside those
  of the node;
* `Record.readerInv_noVars`: an expansion without variables (a cup, an identity);
* `Record.readerInv_two`: an expansion that is the composite or the tensor product of those of two children, the keys
  those of the first child followed by those of the second (juxtaposition, tensor product and composite of maps,
  application);
* `Record.readerInv_same`: the expansion of the child (scalar);
* `Record.readerInv_compFree`: the expansion of the child followed by parts without variables (placed cup, closing);
* `Record.readerInv_rotateShape`, `Record.readerInv_bendShape`: the shapes of a rotation and of a bend.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Keys

theorem KeysAt.trans {k ks ks' : List PlusVarKey} {vb vb' : ℕ} (h : KeysAt k vb ks) (h' : KeysAt ks vb' ks') :
    KeysAt k (vb + vb') ks' := by
  intro m hm
  have e := h' m hm
  have hlt : vb' + m < ks.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at e
    simp [List.getElem?_eq_getElem hm] at e
  rw [show vb + vb' + m = vb + (vb' + m) by omega, h _ hlt, e]

theorem keysAt_append_left (l₁ l₂ : List PlusVarKey) : KeysAt (l₁ ++ l₂) 0 l₁ := fun m hm => by
  rw [Nat.zero_add, List.getElem?_append_left hm]

theorem keysAt_append_right (l₁ l₂ : List PlusVarKey) : KeysAt (l₁ ++ l₂) l₁.length l₂ := fun m _ => by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem keysAt_self (l : List PlusVarKey) : KeysAt l 0 l := fun m _ => by rw [Nat.zero_add]

end Keys

section NoVars

variable {n : ℕ} {S : CouponSignature n}

theorem varLetters_eq_nil_of_varKinds {c : CExpr S} (h : CExpr.varKinds c = []) (vb o : ℕ) : varLetters c vb o = [] := by
  rcases hc : varLetters c vb o with _ | ⟨⟨x, v⟩, l⟩
  · rfl
  · have := varLetters_snd_range c vb o x v (by rw [hc]; exact List.mem_cons_self)
    rw [h] at this
    simp at this
    omega

theorem nVars_eq_zero_of_varKinds {c : CExpr S} (h : CExpr.varKinds c = []) : nVars c = 0 := by
  show (CExpr.varKinds c).length = 0
  rw [h]; rfl

end NoVars

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {kT kD : List PlusVarKey} {envT : ℕ → List PlusVarKey}
  {envD : ℕ → KeyParts}

variable (Cat K r leg cands ext Δr kD envD) in
/-- **A seat of the node `i` standing at the leaf `o`**: a place of its disc, of its construction or of its local
tensor in its port in the disc of the root, carrying the keys of that part. -/
def Record.ReaderSeat (i o : ℕ) : Prop :=
  (∃ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' ∧ Record.DSliceDisc Cat r Δr kD envD i Pth F) ∨
  (∃ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' ∧
    Record.DSliceBody Cat r Δr kD envD i Pth Bimg Bpost) ∨
  (∃ Pth t, Record.DLinkPort Cat K r leg cands ext Δr i o Pth t ∧ Record.DSlicePort Cat r Δr kD envD i Pth t)

variable (Cat K r leg cands ext Δr kD envD) in
/-- **A seat or no variables**: a seat of the node, or an expansion without variables (where no reader is asked for). -/
def Record.ReaderSeatV (i o : ℕ) : Prop :=
  Record.ReaderSeat Cat K r leg cands ext Δr kD envD i o ∨ CExpr.varKinds (Record.xAt Cat K r i) = []

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => Record.ReaderInv Cat K r leg cands ext extMap U Δr kT kD envT envD
local notation "𝐆" => Record.ReaderGoal Cat K r leg cands ext extMap U Δr kT kD
local notation "𝐒" => Record.ReaderSeat Cat K r leg cands ext Δr kD envD
local notation "𝐒𝐕" => Record.ReaderSeatV Cat K r leg cands ext Δr kD envD

/-- **The invariant from the readers at every seat.** -/
theorem Record.readerInv_of_goal {i o : ℕ}
    (h : ∀ iT vbT, PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT → Record.TSlice kT envT i vbT →
      𝐒 i o → 𝐆 i o vbT) : 𝐑 i o :=
  ⟨fun iT vbT hP hT Pth F σ E' hl hs => h iT vbT hP hT (Or.inl ⟨Pth, F, σ, E', hl, hs⟩),
    fun iT vbT hP hT Pth Bi Bp σ E' hl hs => h iT vbT hP hT (Or.inr (Or.inl ⟨Pth, Bi, Bp, σ, E', hl, hs⟩)),
    fun iT vbT hP hT Pth t hl hs => h iT vbT hP hT (Or.inr (Or.inr ⟨Pth, t, hl, hs⟩))⟩

/-- **The readers at a seat**, from the invariant. -/
theorem Record.readerGoal_of_seat {a oa iT vbT : ℕ} (hI : 𝐑 a oa)
    (hP : PosAt (Record.plusD Cat K r) (Record.xAt Cat K r a) oa iT vbT) (hT : Record.TSlice kT envT a vbT)
    (hs : 𝐒 a oa) : 𝐆 a oa vbT := by
  rcases hs with ⟨Pth, F, σ, E', hl, hd⟩ | ⟨Pth, Bi, Bp, σ, E', hl, hd⟩ | ⟨Pth, t, hl, hd⟩
  · exact hI.1 iT vbT hP hT Pth F σ E' hl hd
  · exact hI.2.1 iT vbT hP hT Pth Bi Bp σ E' hl hd
  · exact hI.2.2 iT vbT hP hT Pth t hl hd

/-- **The readers of a child standing in the expansion of a node**: at the place `o₁`, `vb₁` of the expansion of the
child `a` inside that of the node, with the keys of the child inside those of the node from `vb₁` on. -/
theorem Record.readerGoal_of_child {i a o o₁ i₁ vb₁ iT vbT : ℕ}
    (hP : PosAt (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT) (hT : Record.TSlice kT envT i vbT)
    (hrel : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a) o₁ i₁ vb₁) (hkey : KeysAt (envT i) vb₁ (envT a))
    (hI : 𝐑 a (o + o₁)) (hs : 𝐒𝐕 a (o + o₁)) : 𝐆 a (o + o₁) (vbT + vb₁) := by
  rcases hs with hs | hs
  · exact Record.readerGoal_of_seat hI (hP.trans hrel) (KeysAt.trans hT hkey) hs
  · intro x v _ hv
    rw [varLetters_eq_nil_of_varKinds hs] at hv
    cases hv

/-- **An expansion without variables** has its invariant. -/
theorem Record.readerInv_noVars {i o : ℕ} (h : CExpr.varKinds (Record.xAt Cat K r i) = []) : 𝐑 i o := by
  refine Record.readerInv_of_goal fun _ vbT _ _ _ x v _ hv => ?_
  rw [varLetters_eq_nil_of_varKinds h] at hv
  cases hv

/-- **The composite or the tensor product of the expansions of two children**, the keys of the node those of the first
child followed by those of the second: every seat of the node giving seats of the two children at their leaves. -/
theorem Record.readerInv_two {i o a b : ℕ}
    (hx : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (Record.xAt Cat K r b) ∨
      Record.xAt Cat K r i = .tensor (Record.xAt Cat K r a) (Record.xAt Cat K r b))
    (hk : envT i = envT a ++ envT b) (hcnt : (envT a).length = nVars (Record.xAt Cat K r a))
    (hIa : 𝐑 a o) (hIb : 𝐑 b (o + leafCount (Record.xAt Cat K r a)))
    (hseat : 𝐒𝐕 i o → 𝐒𝐕 a o ∧ 𝐒𝐕 b (o + leafCount (Record.xAt Cat K r a))) : 𝐑 i o := by
  refine Record.readerInv_of_goal fun iT vbT hP hT hs x v hU hv => ?_
  obtain ⟨hsa, hsb⟩ := hseat (Or.inl hs)
  have ka : KeysAt (envT i) 0 (envT a) := hk ▸ keysAt_append_left _ _
  have kb : KeysAt (envT i) (nVars (Record.xAt Cat K r a)) (envT b) := hcnt ▸ hk ▸ keysAt_append_right _ _
  rcases hx with hx | hx
  · have hv' := hv
    rw [hx] at hv'
    rcases List.mem_append.mp hv' with h1 | h1
    · have ra : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a) 0 1 0 := by rw [hx]; exact PosAt.refl.compL
      have := Record.readerGoal_of_child hP hT ra ka (by simpa using hIa) (by simpa using hsa)
      simp only [Nat.add_zero] at this
      exact this x v hU h1
    · have rb : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r b) (0 + leafCount (Record.xAt Cat K r a))
          (0 + 1 + nComp (Record.xAt Cat K r a)) (0 + nVars (Record.xAt Cat K r a)) := by
        rw [hx]; exact PosAt.refl.compR
      simp only [Nat.zero_add] at rb
      exact Record.readerGoal_of_child hP hT rb kb hIb hsb x v hU h1
  · have hv' := hv
    rw [hx] at hv'
    rcases List.mem_append.mp hv' with h1 | h1
    · have ra : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a) 0 0 0 := by rw [hx]; exact PosAt.refl.tens_l
      have := Record.readerGoal_of_child hP hT ra ka (by simpa using hIa) (by simpa using hsa)
      simp only [Nat.add_zero] at this
      exact this x v hU h1
    · have rb : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r b) (0 + leafCount (Record.xAt Cat K r a))
          (0 + nComp (Record.xAt Cat K r a)) (0 + nVars (Record.xAt Cat K r a)) := by
        rw [hx]; exact PosAt.refl.tens_r
      simp only [Nat.zero_add] at rb
      exact Record.readerGoal_of_child hP hT rb kb hIb hsb x v hU h1

/-- **The expansion of the child**, with its keys (scalar). -/
theorem Record.readerInv_same {i o a : ℕ} (hx : Record.xAt Cat K r i = Record.xAt Cat K r a) (hk : envT i = envT a)
    (hIa : 𝐑 a o) (hseat : 𝐒𝐕 i o → 𝐒𝐕 a o) : 𝐑 i o := by
  refine Record.readerInv_of_goal fun iT vbT hP hT hs x v hU hv => ?_
  have ra : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a) 0 0 0 := by rw [hx]; exact PosAt.refl
  have := Record.readerGoal_of_child hP hT ra (hk ▸ keysAt_self _) (by simpa using hIa) (by simpa using hseat (Or.inl hs))
  simp only [Nat.add_zero] at this
  exact this x v hU (by rw [← hx]; exact hv)

/-- **The expansion of the child followed by parts without variables**, with its keys (placed cup, closing). -/
theorem Record.readerInv_compFree {i o a : ℕ} {C : CExpr P.R.signature}
    (hx : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) C) (hC : CExpr.varKinds C = []) (hk : envT i = envT a)
    (hIa : 𝐑 a o) (hseat : 𝐒𝐕 i o → 𝐒𝐕 a o) : 𝐑 i o := by
  refine Record.readerInv_of_goal fun iT vbT hP hT hs x v hU hv => ?_
  have ra : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a) 0 1 0 := by rw [hx]; exact PosAt.refl.compL
  have := Record.readerGoal_of_child hP hT ra (hk ▸ keysAt_self _) (by simpa using hIa) (by simpa using hseat (Or.inl hs))
  simp only [Nat.add_zero] at this
  rw [hx] at hv
  simp only [varLetters, varLetters_eq_nil_of_varKinds hC, List.append_nil] at hv
  exact this x v hU hv

/-- **The shape of a rotation**: cups of ports, then the expansion of the child between identities of ports, then caps
and identities of ports, with the keys of the child. -/
theorem Record.readerInv_rotateShape {i o a : ℕ} {A B₁ B₂ C : CExpr P.R.signature}
    (hx : Record.xAt Cat K r i = .comp A (.comp (.tensor B₁ (.tensor (Record.xAt Cat K r a) B₂)) C))
    (hA : CExpr.varKinds A = []) (hB₁ : CExpr.varKinds B₁ = []) (hB₂ : CExpr.varKinds B₂ = [])
    (hC : CExpr.varKinds C = []) (hk : envT i = envT a)
    (hIa : 𝐑 a (o + (leafCount A + leafCount B₁)))
    (hseat : 𝐒𝐕 i o → 𝐒𝐕 a (o + (leafCount A + leafCount B₁))) : 𝐑 i o := by
  refine Record.readerInv_of_goal fun iT vbT hP hT hs x v hU hv => ?_
  have ra : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a) (0 + leafCount A + leafCount B₁)
      (0 + 1 + nComp A + 1 + nComp B₁) (0 + nVars A + nVars B₁) := by
    rw [hx]; exact PosAt.refl.compR.compL.tens_r.tens_l
  rw [nVars_eq_zero_of_varKinds hA, nVars_eq_zero_of_varKinds hB₁, Nat.zero_add, Nat.zero_add,
    Nat.add_assoc] at ra
  have := Record.readerGoal_of_child hP hT ra (hk ▸ keysAt_self _) hIa (hseat (Or.inl hs))
  simp only [Nat.add_zero] at this
  rw [hx] at hv
  simp only [varLetters, varLetters_eq_nil_of_varKinds hA, varLetters_eq_nil_of_varKinds hB₁,
    varLetters_eq_nil_of_varKinds hB₂, varLetters_eq_nil_of_varKinds hC, List.append_nil, List.nil_append,
    nVars_eq_zero_of_varKinds hA, nVars_eq_zero_of_varKinds hB₁, Nat.add_zero, leafCount] at hv
  rw [show o + leafCount A + leafCount B₁ = o + (leafCount A + leafCount B₁) by omega] at hv
  exact this x v hU hv

/-- **The shape of a bend**: cups and identities of ports, then identities of ports beside the expansion of the child,
with the keys of the child. -/
theorem Record.readerInv_bendShape {i o a : ℕ} {A B : CExpr P.R.signature}
    (hx : Record.xAt Cat K r i = .comp A (.tensor B (Record.xAt Cat K r a)))
    (hA : CExpr.varKinds A = []) (hB : CExpr.varKinds B = []) (hk : envT i = envT a)
    (hIa : 𝐑 a (o + (leafCount A + leafCount B)))
    (hseat : 𝐒𝐕 i o → 𝐒𝐕 a (o + (leafCount A + leafCount B))) : 𝐑 i o := by
  refine Record.readerInv_of_goal fun iT vbT hP hT hs x v hU hv => ?_
  have ra : PosAt (Record.xAt Cat K r i) (Record.xAt Cat K r a) (0 + leafCount A + leafCount B)
      (0 + 1 + nComp A + nComp B) (0 + nVars A + nVars B) := by
    rw [hx]; exact PosAt.refl.compR.tens_r
  rw [nVars_eq_zero_of_varKinds hA, nVars_eq_zero_of_varKinds hB, Nat.zero_add, Nat.zero_add, Nat.add_assoc] at ra
  have := Record.readerGoal_of_child hP hT ra (hk ▸ keysAt_self _) hIa (hseat (Or.inl hs))
  simp only [Nat.add_zero] at this
  rw [hx] at hv
  simp only [varLetters, varLetters_eq_nil_of_varKinds hA, varLetters_eq_nil_of_varKinds hB, List.nil_append,
    nVars_eq_zero_of_varKinds hA, nVars_eq_zero_of_varKinds hB, Nat.add_zero] at hv
  rw [show o + leafCount A + leafCount B = o + (leafCount A + leafCount B) by omega] at hv
  exact this x v hU hv

end SymPlGH.Paper.Section14Record
