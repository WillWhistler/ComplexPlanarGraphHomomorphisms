module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeFill
public import SymPlGH.Paper.Section14RecordPlusEval

/-!
# The nodes of the public and the private expressions filled alike (Lemma 14.37)

At every node other than a detached tree and a fixed tensor, the expansion `D⁺` of the node (`nodePlus`) on two
environments related at every node is filled alike from the pairs of the environments (`nodePlus_fill`): its pieces
other than the expressions of the environment are equal and have their tables at the labels `L` (the transports), and
no composite of it is a special pair (`IsSpecialT`, a private composite starting with a table outside `L`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Opt

variable {α β : Type}

/-- Two options related: both none, or both some and related. -/
def OptRel (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem OptRel.bind {γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {o : Option α} {o' : Option β}
    (h : OptRel R o o') {f : α → Option γ} {f' : β → Option δ} (hf : ∀ a b, R a b → OptRel R' (f a) (f' b)) :
    OptRel R' (o.bind f) (o'.bind f') := by
  cases o <;> cases o' <;> simp only [OptRel] at h <;> first | trivial | exact hf _ _ h | exact h.elim

theorem OptRel.bind_same {γ δ ε : Type} {R' : γ → δ → Prop} (o : Option ε) {f : ε → Option γ} {f' : ε → Option δ}
    (hf : ∀ x, OptRel R' (f x) (f' x)) : OptRel R' (o.bind f) (o.bind f') := by
  cases o
  · trivial
  · exact hf _

theorem OptRel.map {γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop} {o : Option α} {o' : Option β}
    (h : OptRel R o o') {f : α → γ} {f' : β → δ} (hf : ∀ a b, R a b → R' (f a) (f' b)) :
    OptRel R' (o.map f) (o'.map f') := by
  cases o <;> cases o' <;> simp only [OptRel] at h <;> first | trivial | exact hf _ _ h | exact h.elim

theorem OptRel.map_same {γ δ ε : Type} {R' : γ → δ → Prop} (o : Option ε) {f : ε → γ} {f' : ε → δ}
    (hf : ∀ x, R' (f x) (f' x)) : OptRel R' (o.map f) (o.map f') := by
  cases o
  · trivial
  · exact hf _

theorem OptRel.mono {R R' : α → β → Prop} {o : Option α} {o' : Option β} (h : OptRel R o o')
    (hf : ∀ a b, R a b → R' a b) : OptRel R' o o' := by
  cases o <;> cases o' <;> simp only [OptRel] at h ⊢ <;> first | trivial | exact hf _ _ h

theorem OptRel.some {R : α → β → Prop} {a : α} {b : β} (h : R a b) : OptRel R (some a) (some b) := h

end Opt

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **A special pair**: a private composite starting with a table at a label outside `L` (an island core). -/
def IsSpecialT (L : ℕ → Prop) (_c c' : CExpr P.R.signature) : Prop :=
  ∃ l s t b, c' = .comp (.table l s t) b ∧ ¬ L l

/-- A private expression which is not a table outside `L`. -/
def NotBad (L : ℕ → Prop) (c : CExpr P.R.signature) : Prop := ∀ l s t, c = .table l s t → L l

theorem notSpecial_comp (L : ℕ → Prop) {a b a' b' : CExpr P.R.signature} (h : NotBad L a') :
    ¬ IsSpecialT L (.comp a b) (.comp a' b') := by
  rintro ⟨l, s, t, b₀, he, hl⟩
  injection he with h₁ _
  exact hl (h l s t h₁)

theorem notSpecial_tensor (L : ℕ → Prop) {a b a' b' : CExpr P.R.signature} :
    ¬ IsSpecialT L (.tensor a b) (.tensor a' b') := by
  rintro ⟨l, s, t, b₀, he, _⟩
  cases he

variable (ws : WordProgram)

theorem notBad_idPorts (L : ℕ → Prop) : ∀ ps, NotBad L (Cat.idPorts ws ps)
  | [] => fun _ _ _ h => by cases h
  | [_] => fun _ _ _ h => by cases h
  | _ :: _ :: _ => fun _ _ _ h => by cases h

theorem notBad_cupPorts (L : ℕ → Prop) : ∀ ps, NotBad L (Cat.cupPorts ws ps)
  | [] => fun _ _ _ h => by cases h
  | [_] => fun _ _ _ h => by cases h
  | _ :: _ :: _ => fun _ _ _ h => by cases h

theorem notBad_capPorts (L : ℕ → Prop) : ∀ ps, NotBad L (Cat.capPorts ws ps)
  | [] => fun _ _ _ h => by cases h
  | [_] => fun _ _ _ h => by cases h
  | _ :: _ :: _ => fun _ _ _ h => by cases h

theorem tablesIn_idPorts (L : ℕ → Prop) : ∀ ps, (Cat.idPorts ws ps).TablesIn L
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨trivial, tablesIn_idPorts L (q :: ps)⟩

theorem tablesIn_cupPorts (L : ℕ → Prop) : ∀ ps, (Cat.cupPorts ws ps).TablesIn L
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨trivial, trivial, tablesIn_cupPorts L (q :: ps), trivial⟩

theorem tablesIn_capPorts (L : ℕ → Prop) : ∀ ps, (Cat.capPorts ws ps).TablesIn L
  | [] => trivial
  | [_] => trivial
  | _ :: q :: ps => ⟨⟨tablesIn_idPorts Cat ws L _, trivial, tablesIn_idPorts Cat ws L _⟩, tablesIn_capPorts L (q :: ps)⟩

theorem tablesIn_transB (L : ℕ → Prop) (hL : L Cat.transLabel) (a : ℕ × Bool) (M : ℕ) :
    (Cat.transB ws a M).TablesIn L :=
  ⟨hL, trivial, trivial⟩

theorem tablesIn_transF (L : ℕ → Prop) (hL : L Cat.transLabel) : ∀ (D : List (ℕ × Bool)) (M : ℕ),
    (Cat.transF ws D M).TablesIn L
  | [], _ => trivial
  | [a], M => tablesIn_transB Cat ws L hL a M
  | a :: b :: D, M => ⟨⟨trivial, tablesIn_transF L hL (b :: D) M⟩,
      tablesIn_transB Cat ws L hL a _, tablesIn_idPorts Cat ws L _⟩

/-- **The side of a rotation is filled alike** from its expression: it is the expression itself, or a transport
whose tables are at the labels `L`. -/
theorem fill_sideE (L : ℕ → Prop) (hL : L Cat.transLabel) (hole : CExpr P.R.signature → CExpr P.R.signature → Prop)
    {x x' : CExpr P.R.signature} (h : Fill L (IsSpecialT L) hole x x') (D : List (ℕ × Bool)) (ok : Bool)
    (wires tgt : List Item) :
    Fill L (IsSpecialT L) hole (Cat.sideE ws D ok wires tgt x) (Cat.sideE ws D ok wires tgt x') := by
  unfold PlusCatalogue.sideE
  split
  · unfold PlusCatalogue.sideCore
    split
    · exact Fill.same (tablesIn_idPorts Cat ws L _)
    · split
      · split_ifs
        · exact Fill.same ⟨⟨trivial, tablesIn_idPorts Cat ws L _, trivial⟩, ⟨trivial,
            tablesIn_transF Cat ws L hL _ _, trivial⟩, trivial, tablesIn_idPorts Cat ws L _, trivial⟩
        · exact h
      · split_ifs
        · exact Fill.same ⟨⟨tablesIn_cupPorts Cat ws L _, trivial, tablesIn_idPorts Cat ws L _⟩,
            ⟨tablesIn_idPorts Cat ws L _, tablesIn_transF Cat ws L hL _ _, tablesIn_idPorts Cat ws L _⟩,
            tablesIn_idPorts Cat ws L _, trivial, tablesIn_capPorts Cat ws L _⟩
        · exact h
      · exact h
    · exact h
  · exact h

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-- A node other than a detached tree and a fixed tensor. -/
def ENode.Ordinary : ENode → Prop
  | .detached _ _ => False
  | .fixed _ _ _ => False
  | .fixedMap _ _ _ => False
  | _ => True

/-- **The expansion of an ordinary node on two related environments is filled alike** from their pairs. -/
theorem nodePlus_fill (L : ℕ → Prop) (hL : L Cat.transLabel) (hole : CExpr P.R.signature → CExpr P.R.signature → Prop)
    (legs : ℕ → Option (List Item × List Item)) (env env' : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j, OptRel (fun c c' => hole c c' ∧ NotBad L c') (env j) (env' j)) (i : ℕ) (e : ENode)
    (he : e.Ordinary) :
    OptRel (fun c c' => Fill L (IsSpecialT L) hole c c' ∧ NotBad L c')
      (Cat.nodePlus ws leg K legs env i e) (Cat.nodePlus ws leg K legs env' i e) := by
  have sm : ∀ {c : CExpr P.R.signature}, c.TablesIn L → Fill L (IsSpecialT L) hole c c := fun h => Fill.same h
  have hl : ∀ {c c' : CExpr P.R.signature}, hole c c' ∧ NotBad L c' → Fill L (IsSpecialT L) hole c c' :=
    fun h => Fill.hole h.1
  have tId := tablesIn_idPorts Cat ws L
  have tCu := tablesIn_cupPorts Cat ws L
  have tCa := tablesIn_capPorts Cat ws L
  cases e with
  | fixed _ _ _ => exact he.elim
  | fixedMap _ _ _ => exact he.elim
  | detached _ _ => exact he.elim
  | cup p => exact OptRel.some ⟨sm trivial, fun _ _ _ h => by cases h⟩
  | ident p => exact OptRel.some ⟨sm trivial, fun _ _ _ h => by cases h⟩
  | juxt a b =>
      exact (henv a).bind fun x x' hx => (henv b).map fun y y' hy =>
        ⟨Fill.tensor (hl hx) (hl hy) (notSpecial_tensor L), fun _ _ _ h => by cases h⟩
  | mtensor a b =>
      exact (henv a).bind fun x x' hx => (henv b).map fun y y' hy =>
        ⟨Fill.tensor (hl hx) (hl hy) (notSpecial_tensor L), fun _ _ _ h => by cases h⟩
  | apply m a =>
      exact (henv a).bind fun x x' hx => (henv m).map fun y y' hy =>
        ⟨Fill.comp (hl hx) (hl hy) (notSpecial_comp L hx.2), fun _ _ _ h => by cases h⟩
  | mcomp a b =>
      exact (henv a).bind fun x x' hx => (henv b).map fun y y' hy =>
        ⟨Fill.comp (hl hx) (hl hy) (notSpecial_comp L hx.2), fun _ _ _ h => by cases h⟩
  | scalar _ a =>
      change OptRel _ (env a) (env' a)
      exact (henv a).mono fun x x' hx => ⟨hl hx, hx.2⟩
  | placeCup p a k =>
      exact (henv a).bind fun x x' hx => OptRel.bind_same _ fun la => OptRel.map_same _ fun c =>
        ⟨Fill.comp (hl hx) (Fill.tensor (sm (tId _)) (Fill.tensor (sm trivial) (sm (tId _)) (notSpecial_tensor L))
          (notSpecial_tensor L)) (notSpecial_comp L hx.2), fun _ _ _ h => by cases h⟩
  | close a k p =>
      exact (henv a).bind fun x x' hx => OptRel.bind_same _ fun la => OptRel.bind_same _ fun c =>
        OptRel.map_same _ fun dd =>
        ⟨Fill.comp (hl hx) (Fill.tensor (sm (tId _)) (Fill.tensor (sm trivial) (sm (tId _)) (notSpecial_tensor L))
          (notSpecial_tensor L)) (notSpecial_comp L hx.2), fun _ _ _ h => by cases h⟩
  | rotate a k =>
      exact (henv a).bind fun x x' hx => OptRel.bind_same _ fun la => OptRel.map_same _ fun c =>
        ⟨Fill.comp (sm (tCu _))
          (Fill.comp (Fill.tensor (sm (tId _)) (Fill.tensor (hl hx) (sm (tId _)) (notSpecial_tensor L))
              (notSpecial_tensor L))
            (Fill.tensor (sm (tCa _)) (sm (tId _)) (notSpecial_tensor L))
            (notSpecial_comp L (fun _ _ _ h => by cases h)))
          (notSpecial_comp L (notBad_cupPorts Cat ws L _)), fun _ _ _ h => by cases h⟩
  | bend a k =>
      exact (henv a).bind fun x x' hx => OptRel.bind_same _ fun la => OptRel.map_same _ fun c =>
        ⟨Fill.comp (Fill.tensor (sm (tCu _)) (sm (tId _)) (notSpecial_tensor L))
          (Fill.tensor (sm (tId _)) (hl hx) (notSpecial_tensor L))
          (notSpecial_comp L (fun _ _ _ h => by cases h)), fun _ _ _ h => by cases h⟩
  | rotMap tR tL j k =>
      exact (henv tR).bind fun xR xR' hR => (henv tL).bind fun xL xL' hL' => (henv j).bind fun xJ xJ' hJ =>
        OptRel.bind_same _ fun lR => OptRel.bind_same _ fun lL => OptRel.bind_same _ fun lJ =>
        OptRel.bind_same _ fun cJ => OptRel.bind_same _ fun cR => OptRel.bind_same _ fun cL =>
        OptRel.bind_same _ fun cLt => OptRel.map_same _ fun cRt =>
        ⟨Fill.comp (Fill.tensor (sm (tId _)) (sm (tCu _)) (notSpecial_tensor L))
          (Fill.comp (Fill.tensor
              (Fill.comp (Fill.tensor (sm (tId _)) (fill_sideE Cat ws L hL hole (hl hL') _ _ _ _) (notSpecial_tensor L))
                (Fill.tensor (fill_sideE Cat ws L hL hole (hl hR) _ _ _ _) (sm (tId _)) (notSpecial_tensor L))
                (notSpecial_comp L (fun _ _ _ h => by cases h)))
              (sm (tId _)) (notSpecial_tensor L))
            (Fill.comp (Fill.tensor (sm (tId _)) (Fill.tensor (hl hJ) (sm (tId _)) (notSpecial_tensor L))
                (notSpecial_tensor L))
              (Fill.tensor (sm (tCa _)) (sm (tId _)) (notSpecial_tensor L))
              (notSpecial_comp L (fun _ _ _ h => by cases h)))
            (notSpecial_comp L (fun _ _ _ h => by cases h)))
          (notSpecial_comp L (fun _ _ _ h => by cases h)), fun _ _ _ h => by cases h⟩
  | transport p w inv =>
      have key : ∀ o : Option (CExpr P.R.signature), (∀ c, o = some c → c.TablesIn L ∧ NotBad L c) →
          OptRel (fun c c' => Fill L (IsSpecialT L) hole c c' ∧ NotBad L c') o o := by
        intro o ho
        cases o with
        | none => trivial
        | some c => exact ⟨sm (ho c rfl).1, (ho c rfl).2⟩
      refine key _ fun c hc => ?_
      simp only [PlusCatalogue.nodePlus] at hc
      split at hc
      · split_ifs at hc <;> simp only [Option.some.injEq] at hc <;> subst hc <;>
          exact ⟨by simp [CExpr.TablesIn, hL], fun _ _ _ h => by cases h⟩
      · split_ifs at hc <;> simp only [Option.some.injEq] at hc <;> subst hc <;>
          exact ⟨by simp [CExpr.TablesIn, hL], fun _ _ _ h => by cases h⟩
      · cases hc

end SymPlGH.Paper.Section14Record
