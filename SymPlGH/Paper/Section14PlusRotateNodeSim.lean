module

public import SymPlGH.Paper.Section14PlusCodesTo
public import SymPlGH.Paper.Section14PlusNodeSimInv

/-!
# The simulation at a rotation (proof of Lemma 14.36, with Lemma 14.43)

At a rotation `.rotate a k` of a node by the items `Y = c₁` of its target, the expansion is the cup of `Y^∨`, the node
beside the identities of `Y^∨` and `Y`, and the cap of `Y` beside the identity of the rest; the family of discs wraps
the disc of the node by the duals of the items of `Y`, from the innermost outwards (`wrapItems`), and pairs `Y^∨` with
the first part of the front. The wraps code into a composite of cups and identities followed by the disc of the node
beside the identities of `Y^∨` and `Y` (`codesTo_wrapItems`), so the parts of the rotation simulate its expansion when
the cups of the wraps and the pairing agree with the cup and the cap of the expansion as maps
(`nodeSimStepCI'_rotate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-! ## Codings of identities, and composites along equal words -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-- **Two codings of one compressed expression up to alikeness are alike.** -/
theorem CodesA.alike_of {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'}
    (hx : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks x) (hy : CodesA (Dt := Dt) (X := X) (ws := ws) c α ks y) :
    x.Alike y := by
  obtain ⟨_, _, z, hz, hzx⟩ := hx
  obtain ⟨_, _, z', hz', hzy⟩ := hy
  exact hzx.symm.trans ((CodesC.alike hz hz').trans hzy)

/-- **A composite codes the composite** of codings of its arms whose middle words agree. -/
theorem CodesA.comp' {f g : CExpr S} {α : PlusVarKey → Option (Fin d)} {kf kg : List PlusVarKey}
    {u v v' w : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v' w}
    (hx : CodesA (Dt := Dt) (X := X) (ws := ws) f α kf x) (hy : CodesA (Dt := Dt) (X := X) (ws := ws) g α kg y)
    (h : v' = v) : CodesA (Dt := Dt) (X := X) (ws := ws) (.comp f g) α (kf ++ kg) (x.comp (y.cast h rfl)) := by
  subst h
  exact CodesA.comp hx hy

theorem CodedE.alike_idW_congr {w w' : List (Fin n)} (h : w = w') :
    (CodedE.idW (Dt := Dt) w).Alike (CodedE.idW (Dt := Dt) w') := by
  subst h
  exact CodedE.Alike.refl _

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}
  {X : CompressedExpansion P.R.signature}

/-- The words of the datum of a list of ports. -/
abbrev portLettersX (X : CompressedExpansion P.R.signature) (ps : List (ℕ × Bool)) : List (Fin P.R.letters) :=
  (Cat.pws ws ps).map X.letterOf

theorem pws_append' (ps qs : List (ℕ × Bool)) : Cat.pws ws (ps ++ qs) = Cat.pws ws ps ++ Cat.pws ws qs := by
  simp [PlusCatalogue.pws]

/-- **The identity of a list of ports codes the identity of its words.** -/
theorem codesA_idPorts (α : PlusVarKey → Option (Fin d)) : ∀ ps : List (ℕ × Bool),
    CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (Cat.idPorts ws ps) α []
      (CodedE.idW (portLettersX Cat ws X ps))
  | [] => codesA_identity _ α (by simp [portLettersX, word_emptyPort, PlusCatalogue.pws])
  | [q] => codesA_identity _ α (by simp [portLettersX, PlusCatalogue.pws])
  | q :: q' :: ps => by
      have h := CodesA.tensor (codesA_identity (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) q α rfl)
        (codesA_idPorts α (q' :: ps))
      refine h.alike ((CodedE.alike_idW_tensor _ _).trans (CodedE.alike_idW_congr ?_))
      simp [portLettersX, PlusCatalogue.pws]

/-- **Every coding of the identity of a list of ports is alike to the identity of its words.** -/
theorem CodesA.idPorts_alike {α : PlusVarKey → Option (Fin d)} {ps : List (ℕ × Bool)} {u v : List (Fin P.R.letters)}
    {x : CodedE Dt u v} (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (Cat.idPorts ws ps) α [] x) :
    x.Alike (CodedE.idW (portLettersX Cat ws X ps)) :=
  h.alike_of (codesA_idPorts Cat ws α ps)

/-! ## Whiskered expressions -/

/-- The identity of the leaves of a string. -/
abbrev idL (W : Word) : CExpr P.R.signature := Cat.idPorts ws (Section14Composite.leafPorts Cat ws W)

/-- **An expression beside the identities of the leaves of two strings.** -/
def whC (p q : Word) (c : CExpr P.R.signature) : CExpr P.R.signature := .tensor (idL Cat ws p) (.tensor c (idL Cat ws q))

/-- The keys of an expression beside two identities. -/
abbrev whKeys (k : List PlusVarKey) : List PlusVarKey := [] ++ (k ++ [])

theorem plusVarCount_idL (W : Word) : plusVarCount (idL Cat ws W) = 0 := plusVarCount_idPorts Cat ws _

theorem plusVarCount_whC (p q : Word) (c : CExpr P.R.signature) :
    plusVarCount (whC Cat ws p q c) = plusVarCount c := by
  simp [whC, plusVarCount, plusVarCount_idL]

theorem portLettersX_leaf_append (a b : Word) :
    portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (a ++ b)) =
      portLettersX Cat ws X (Section14Composite.leafPorts Cat ws a) ++ portLettersX Cat ws X (Section14Composite.leafPorts Cat ws b) := by
  simp [portLettersX, Section14Composite.leafPorts, PlusCatalogue.pws]

/-- **The codings of an expression beside two identities** are the codings of the expression, whiskered. -/
theorem CodesA.whC_inv {p q : Word} {c : CExpr P.R.signature} {α : PlusVarKey → Option (Fin d)}
    {k : List PlusVarKey} {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (whC Cat ws p q c) α (whKeys k) x)
    (hc : plusVarCount c = k.length) :
    ∃ (u₁ v₁ : List (Fin P.R.letters)) (y : CodedE Dt u₁ v₁),
      CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) c α k y ∧
        (y.wh (portLettersX Cat ws X (Section14Composite.leafPorts Cat ws p)) (portLettersX Cat ws X (Section14Composite.leafPorts Cat ws q))).Alike x := by
  obtain ⟨_, _, _, _, iP, z, hiP, hz, a1⟩ := h.tensor_split (plusVarCount_idL Cat ws p)
  obtain ⟨_, _, _, _, y, iQ, hy, hiQ, a2⟩ := hz.tensor_split hc
  refine ⟨_, _, y, hy, ?_⟩
  exact ((hiP.idPorts_alike Cat ws).symm.tensor ((CodedE.Alike.refl y).tensor (hiQ.idPorts_alike Cat ws).symm |>.trans a2)).trans a1

/-- **A whiskered expression is coded by the identities beside a coding of the expression.** -/
theorem CodesA.whC {p q : Word} {c : CExpr P.R.signature} {α : PlusVarKey → Option (Fin d)}
    {k : List PlusVarKey} {u v : List (Fin P.R.letters)} {y : CodedE Dt u v}
    (hy : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) c α k y) :
    CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (whC Cat ws p q c) α (whKeys k)
      (y.wh (portLettersX Cat ws X (Section14Composite.leafPorts Cat ws p)) (portLettersX Cat ws X (Section14Composite.leafPorts Cat ws q))) :=
  CodesA.tensor (codesA_idPorts Cat ws α _) (CodesA.tensor hy (codesA_idPorts Cat ws α _))

/-- **Whiskering a composite** is composing the whiskered arms. -/
theorem codesTo_whC_comp (p q : Word) {f g : CExpr P.R.signature} {kf kg : List PlusVarKey}
    (cf : plusVarCount f = kf.length) (cg : plusVarCount g = kg.length) :
    CodesTo Dt X (Cat.plusProgram ws) (whC Cat ws p q (.comp f g)) (whKeys (kf ++ kg))
      (.comp (whC Cat ws p q f) (whC Cat ws p q g)) (whKeys kf ++ whKeys kg) := by
  intro α u v x h
  obtain ⟨_, _, w, hw, a⟩ := h.whC_inv Cat ws (by simp [plusVarCount, cf, cg])
  obtain ⟨_, _, _, y1, y2, hy1, hy2, a2⟩ := hw.comp_split cf
  refine (CodesA.comp (hy1.whC Cat ws (p := p) (q := q)) (hy2.whC Cat ws (p := p) (q := q))).alike ?_
  exact (CodedE.alike_wh_comp y1 y2 _ _).symm.trans ((CodedE.Alike.wh _ _ a2).trans a)

/-- **Whiskering twice** is whiskering by the concatenated strings. -/
theorem codesTo_whC_whC (p q p' q' : Word) {f : CExpr P.R.signature} {k : List PlusVarKey}
    (cf : plusVarCount f = k.length) :
    CodesTo Dt X (Cat.plusProgram ws) (whC Cat ws p q (whC Cat ws p' q' f)) (whKeys (whKeys k))
      (whC Cat ws (p ++ p') (q' ++ q) f) (whKeys k) := by
  intro α u v x h
  obtain ⟨_, _, w, hw, a⟩ := h.whC_inv Cat ws (by rw [plusVarCount_whC, cf]; simp)
  obtain ⟨_, _, y, hy, a2⟩ := hw.whC_inv Cat ws cf
  refine (hy.whC Cat ws (p := p ++ p') (q := q' ++ q)).alike ?_
  refine CodedE.Alike.trans ?_ ((CodedE.Alike.wh _ _ a2).trans a)
  refine CodedE.Alike.trans ?_ (CodedE.alike_wh_wh y _ _ _ _).symm
  exact CodedE.alike_wh_words y (portLettersX_leaf_append Cat ws _ _) (portLettersX_leaf_append Cat ws _ _)

/-- **The associativity of composites.** -/
theorem codesTo_comp_assoc {f g h : CExpr P.R.signature} {kf kg kh : List PlusVarKey}
    (cf : plusVarCount f = kf.length) (cg : plusVarCount g = kg.length) :
    CodesTo Dt X (Cat.plusProgram ws) (.comp (.comp f g) h) ((kf ++ kg) ++ kh) (.comp f (.comp g h))
      (kf ++ (kg ++ kh)) := by
  intro α u v x hx
  obtain ⟨_, _, _, y, t, hy, ht, a⟩ := hx.comp_split (by simp [plusVarCount, cf, cg])
  obtain ⟨_, _, _, y1, y2, hy1, hy2, a2⟩ := hy.comp_split cf
  obtain ⟨-, hv2, -⟩ := id a2
  subst hv2
  refine (CodesA.comp hy1 (CodesA.comp hy2 ht)).alike ?_
  exact (CodedE.alike_comp_assoc y1 y2 t).symm.trans ((a2.comp (CodedE.Alike.refl t)).trans a)

/-- **The associativity of composites**, the other way. -/
theorem codesTo_comp_assoc' {f g h : CExpr P.R.signature} {kf kg kh : List PlusVarKey}
    (cf : plusVarCount f = kf.length) (cg : plusVarCount g = kg.length) :
    CodesTo Dt X (Cat.plusProgram ws) (.comp f (.comp g h)) (kf ++ (kg ++ kh)) (.comp (.comp f g) h)
      ((kf ++ kg) ++ kh) := by
  intro α u v x hx
  obtain ⟨_, _, _, y1, t, hy1, ht, a⟩ := hx.comp_split cf
  obtain ⟨_, _, _, y2, y3, hy2, hy3, a2⟩ := ht.comp_split cg
  obtain ⟨hu2, -, -⟩ := id a2
  subst hu2
  refine (CodesA.comp (CodesA.comp hy1 hy2) hy3).alike ?_
  exact (CodedE.alike_comp_assoc y1 y2 y3).trans (((CodedE.Alike.refl y1).comp a2).trans a)

/-! ## The wraps -/

/-- **One wrap by the string `Xw` around an expression**, written out as the term of a wrap (C2) with the empty port
and the identity as its crossings. -/
def wrapStepC (Xw : Word) (C : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (idL Cat ws []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xw)))
    (.comp (.tensor (idL Cat ws Xw) (idL Cat ws (dualStr (plusKinds Cat ws) Xw)))
      (whC Cat ws Xw (dualStr (plusKinds Cat ws) Xw) C))

/-- The keys of one wrap around an expression with the keys `k`. -/
abbrev wrapKeys (k : List PlusVarKey) : List PlusVarKey := ([] ++ []) ++ (([] ++ []) ++ whKeys k)

theorem flatten_wrap (Xw : Word) (Δ : Disc Letter (Section14Composite.Piece P)) :
    flatten Cat ws (Disc.term (plusKinds Cat ws) (.wrap [] Xw (.ident Xw) Δ)) =
      wrapStepC Cat ws Xw (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) := rfl

theorem plusVarCount_wrapStepC (Xw : Word) (C : CExpr P.R.signature) :
    plusVarCount (wrapStepC Cat ws Xw C) = plusVarCount C := by
  simp [wrapStepC, plusVarCount, plusVarCount_idL, plusVarCount_whC, plusVarCount_cupPorts]

/-- **A wrap around a composite of cups and identities followed by a whiskered expression** codes into the wrap of
the cups followed by the expression whiskered by the longer strings. -/
theorem codesTo_wrapStep (Xw L R : Word) {C D : CExpr P.R.signature} {kD : List PlusVarKey}
    (hC : plusVarCount C = 0) (hD : plusVarCount D = kD.length) :
    CodesTo Dt X (Cat.plusProgram ws) (wrapStepC Cat ws Xw (.comp C (whC Cat ws L R D))) (wrapKeys ([] ++ whKeys kD))
      (.comp (wrapStepC Cat ws Xw C) (whC Cat ws (Xw ++ L) (R ++ dualStr (plusKinds Cat ws) Xw) D))
      (wrapKeys [] ++ whKeys kD) := by
  have z1 : plusVarCount (.tensor (idL Cat ws []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xw))) =
      ([] ++ [] : List PlusVarKey).length := by
    simp [plusVarCount, plusVarCount_idL, plusVarCount_cupPorts]
  have z2 : plusVarCount (.tensor (idL Cat ws Xw) (idL Cat ws (dualStr (plusKinds Cat ws) Xw))) =
      ([] ++ [] : List PlusVarKey).length := by
    simp [plusVarCount, plusVarCount_idL]
  have z3 : plusVarCount (whC Cat ws Xw (dualStr (plusKinds Cat ws) Xw) C) = (whKeys ([] : List PlusVarKey)).length := by
    rw [plusVarCount_whC, hC]; rfl
  have hW : plusVarCount (whC Cat ws L R D) = (whKeys kD).length := by
    rw [plusVarCount_whC, hD]; simp
  have s1 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) _ ([] ++ []))
    (CodesTo.comp (CodesTo.refl _ ([] ++ []))
      (codesTo_whC_comp Cat ws (Dt := Dt) (X := X) Xw (dualStr (plusKinds Cat ws) Xw) (kf := []) (kg := whKeys kD) hC hW)
      z2) z1
  have s2 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) _ ([] ++ []))
    (CodesTo.comp (CodesTo.refl _ ([] ++ []))
      (CodesTo.comp (CodesTo.refl _ (whKeys []))
        (codesTo_whC_whC Cat ws (Dt := Dt) (X := X) Xw (dualStr (plusKinds Cat ws) Xw) L R hD) z3) z2) z1
  have s3 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) _ ([] ++ []))
    (codesTo_comp_assoc' Cat ws (Dt := Dt) (X := X) (h := whC Cat ws (Xw ++ L) (R ++ dualStr (plusKinds Cat ws) Xw) D)
      (kh := whKeys kD) z2 z3) z1
  have s4 := codesTo_comp_assoc' Cat ws (Dt := Dt) (X := X)
    (h := whC Cat ws (Xw ++ L) (R ++ dualStr (plusKinds Cat ws) Xw) D) (kh := whKeys kD) z1
    (by simp [plusVarCount, plusVarCount_idL, plusVarCount_whC, hC] :
      plusVarCount (.comp (.tensor (idL Cat ws Xw) (idL Cat ws (dualStr (plusKinds Cat ws) Xw)))
        (whC Cat ws Xw (dualStr (plusKinds Cat ws) Xw) C)) = (([] ++ []) ++ whKeys ([] : List PlusVarKey)).length)
  exact s1.trans (s2.trans (s3.trans s4))

/-- The string of the wrap by the dual of an item. -/
abbrev itemWrapWord (it : Item) : Word := WordNode.dualWord (discLetters Cat ws [it])

/-- **The cups and identities of the wraps by the duals of a list of items** around a composite `C`, from the
innermost outwards. -/
def wrapCupsC : CExpr P.R.signature → List Item → CExpr P.R.signature
  | C, [] => C
  | C, it :: rest => wrapCupsC (wrapStepC Cat ws (itemWrapWord Cat ws it) C) rest

/-- The left string of the wraps by the duals of a list of items, after the string `L`. -/
def wrapLeft : Word → List Item → Word
  | L, [] => L
  | L, it :: rest => wrapLeft (itemWrapWord Cat ws it ++ L) rest

/-- The right string of the wraps by the duals of a list of items, after the string `R`. -/
def wrapRight : Word → List Item → Word
  | R, [] => R
  | R, it :: rest => wrapRight (R ++ dualStr (plusKinds Cat ws) (itemWrapWord Cat ws it)) rest

theorem plusVarCount_wrapCupsC : ∀ (C : CExpr P.R.signature) (its : List Item), plusVarCount C = 0 →
    plusVarCount (wrapCupsC Cat ws C its) = 0
  | _, [], h => h
  | C, it :: rest, h => plusVarCount_wrapCupsC _ rest (by rw [plusVarCount_wrapStepC, h])

theorem wrapItems_cons (Δ : Disc Letter (Section14Composite.Piece P)) (it : Item) (rest : List Item) :
    wrapItems Cat ws Δ (it :: rest) =
      wrapItems Cat ws (.wrap [] (itemWrapWord Cat ws it) (.ident (itemWrapWord Cat ws it)) Δ) rest := rfl

theorem plusVarCount_wrapItems : ∀ (Δ : Disc Letter (Section14Composite.Piece P)) (its : List Item),
    plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) (wrapItems Cat ws Δ its))) =
      plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ))
  | _, [] => rfl
  | Δ, it :: rest => by
      rw [wrapItems_cons, plusVarCount_wrapItems _ rest, flatten_wrap, plusVarCount_wrapStepC]

/-- **The wraps of a disc code into the cups of the wraps followed by the disc beside the strings of the wraps.** -/
theorem codesTo_wrapItems {D : CExpr P.R.signature} {kD : List PlusVarKey} (hD : plusVarCount D = kD.length) :
    ∀ (its : List Item) (Δ₀ : Disc Letter (Section14Composite.Piece P)) (C : CExpr P.R.signature) (L R : Word),
      plusVarCount C = 0 → plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ₀)) = kD.length →
      CodesTo Dt X (Cat.plusProgram ws) (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ₀)) kD
        (.comp C (whC Cat ws L R D)) ([] ++ whKeys kD) →
      CodesTo Dt X (Cat.plusProgram ws) (flatten Cat ws (Disc.term (plusKinds Cat ws) (wrapItems Cat ws Δ₀ its))) kD
        (.comp (wrapCupsC Cat ws C its) (whC Cat ws (wrapLeft Cat ws L its) (wrapRight Cat ws R its) D))
        ([] ++ whKeys kD)
  | [], _, _, _, _, _, _, h => h
  | it :: rest, Δ₀, C, L, R, hC, hΔ, h => by
      rw [wrapItems_cons]
      refine codesTo_wrapItems hD rest _ _ _ _ (by rw [plusVarCount_wrapStepC, hC]) (by rw [flatten_wrap,
        plusVarCount_wrapStepC, hΔ]) ?_
      rw [flatten_wrap]
      have c0 : plusVarCount (.tensor (idL Cat ws []) (Cat.cupPorts ws
          (Section14Composite.leafPorts Cat ws (itemWrapWord Cat ws it)))) = ([] ++ [] : List PlusVarKey).length := by
        simp [plusVarCount, plusVarCount_idL, plusVarCount_cupPorts]
      have c1 : plusVarCount (.tensor (idL Cat ws (itemWrapWord Cat ws it))
          (idL Cat ws (dualStr (plusKinds Cat ws) (itemWrapWord Cat ws it)))) = ([] ++ [] : List PlusVarKey).length := by
        simp [plusVarCount, plusVarCount_idL]
      have cong := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) _ ([] ++ []))
        (CodesTo.comp (CodesTo.refl _ ([] ++ []))
          (CodesTo.tensor (CodesTo.refl (idL Cat ws (itemWrapWord Cat ws it)) [])
            (CodesTo.tensor h (CodesTo.refl (idL Cat ws (dualStr (plusKinds Cat ws) (itemWrapWord Cat ws it))) []) hΔ)
            (plusVarCount_idL Cat ws _))
          c1) c0
      have hW : plusVarCount (.comp C (whC Cat ws L R D)) = ([] ++ whKeys kD).length := by
        simp [plusVarCount, plusVarCount_whC, hC, hD]
      exact (cong.trans (codesTo_wrapStep Cat ws _ L R hC hD)).of_keys (by simp) (by rfl)

/-! ## The identities of the empty word -/

theorem CodedE.alike_wh_nil {u v : List (Fin P.R.letters)} (x : CodedE Dt u v) :
    (x.wh [] []).Alike x := by
  unfold CodedE.wh
  refine CodedE.Alike.trans (y := x.tensor (CodedE.idW [])) ?_ ?_
  · refine CodedE.alike_of_den fun ρ => ?_
    simp only [CodedE.den, CodedE.tensor, CodedE.idW, CodedE.free]
    exact den_tensor_nil_left Dt ρ (Expr.id []) _ rfl _
  · refine ⟨List.append_nil u, List.append_nil v, fun ρ => ?_⟩
    letI := Dt.grp
    have h := (denS_eq_parts Dt (denS_tensor_nil_right Dt ρ x.e (Expr.id (S := P.R.signature) []) rfl
      (x.c (leftLift Dt.σ [] ρ)))).2.2
    simp only [leftLift_nil, cutCodes_of_ge (x.cut ρ)] at h
    simp only [CodedE.den, CodedE.tensor, CodedE.idW, CodedE.free, leftLift_nil]
    exact h

/-- **An expression codes into itself beside the identities of the empty word.** -/
theorem codesTo_whC_nil {D : CExpr P.R.signature} {kD : List PlusVarKey} :
    CodesTo Dt X (Cat.plusProgram ws) D kD (whC Cat ws [] [] D) (whKeys kD) := by
  intro α u v x h
  exact (h.whC Cat ws (p := []) (q := [])).alike (CodedE.alike_wh_nil x)

/-- The cups and identities of one wrap by the string `Xw`, with nothing inside. -/
def firstCupsC (Xw : Word) : CExpr P.R.signature :=
  .comp (.tensor (idL Cat ws []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xw)))
    (.tensor (idL Cat ws Xw) (idL Cat ws (dualStr (plusKinds Cat ws) Xw)))

theorem plusVarCount_firstCupsC (Xw : Word) : plusVarCount (firstCupsC Cat ws Xw) = 0 := by
  simp [firstCupsC, plusVarCount, plusVarCount_idL, plusVarCount_cupPorts]

/-- **One wrap around an expression** is its cups and identities followed by the expression beside the strings. -/
theorem codesTo_wrapFirst (Xw : Word) {D : CExpr P.R.signature} {kD : List PlusVarKey} :
    CodesTo Dt X (Cat.plusProgram ws) (wrapStepC Cat ws Xw D) kD
      (.comp (firstCupsC Cat ws Xw) (whC Cat ws Xw (dualStr (plusKinds Cat ws) Xw) D)) ([] ++ whKeys kD) := by
  have h := codesTo_comp_assoc' Cat ws (Dt := Dt) (X := X)
    (f := .tensor (idL Cat ws []) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xw)))
    (g := .tensor (idL Cat ws Xw) (idL Cat ws (dualStr (plusKinds Cat ws) Xw)))
    (h := whC Cat ws Xw (dualStr (plusKinds Cat ws) Xw) D) (kf := [] ++ []) (kg := [] ++ []) (kh := whKeys kD)
    (by simp [plusVarCount, plusVarCount_idL, plusVarCount_cupPorts]) (by simp [plusVarCount, plusVarCount_idL])
  exact h.of_keys (by simp) rfl

/-! ## The words of the wraps -/

theorem discLetters_cons' (it : Item) (rest : List Item) :
    discLetters Cat ws (it :: rest) = discLetters Cat ws [it] ++ discLetters Cat ws rest := by
  simp [discLetters, PlusCatalogue.ports, PlusCatalogue.pws]

theorem wrapLeft_eq : ∀ (L : Word) (its : List Item),
    wrapLeft Cat ws L its = WordNode.dualWord (discLetters Cat ws its) ++ L
  | L, [] => by simp [wrapLeft, discLetters, PlusCatalogue.ports, PlusCatalogue.pws, WordNode.dualWord]
  | L, it :: rest => by
      rw [wrapLeft, wrapLeft_eq _ rest, discLetters_cons', dualWord_append']
      simp

theorem wrapRight_eq : ∀ (R : Word) (its : List Item), wrapRight Cat ws R its = R ++ discLetters Cat ws its
  | R, [] => by simp [wrapRight, discLetters, PlusCatalogue.ports, PlusCatalogue.pws]
  | R, it :: rest => by
      rw [wrapRight, wrapRight_eq _ rest, discLetters_cons' Cat ws it rest, dualStr_eq, dualWord_dualWord'']
      simp

/-! ## The rotation -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-- **The simulation before a map of value one**: a composite with a map of value one before the first expression
simulates as the first expression. -/
theorem ptSim_comp_valueOne_left {A : Set (PlusVarKey → Option (Fin d))} {I y D : CExpr S}
    {ky kD : List PlusVarKey} (h : PTSim Dt X ws A y ky D kD) (hI : ValueOne Dt X ws I) :
    PTSim Dt X ws A (.comp I y) ([] ++ ky) D kD := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨v, ef, eg, pf, pg, hef, heg, rfl, rfl, hden⟩ := den_comp_keys Dt hT [] ky hI.1
  obtain ⟨huv, h1⟩ := hI.2 _ _ ef pf hef
  subst huv
  obtain ⟨rfl, rfl, ha, hb⟩ := h _ _ _ _ eg eD pg psD heg hD
  refine ⟨rfl, rfl, fun ρ α hα => ?_, hb⟩
  rw [hden, keyCodesL_nil, Dt.den_free_one ρ (eq_of_heq h1), Matrix.mul_one]
  exact ha ρ α hα

end Generic

variable (A : Set (PlusVarKey → Option (Fin d)))

/-- **The expansion of a rotation** of the expansion `x` of a node by the first part `c.1` of its target items. -/
def rotTextE (x : CExpr P.R.signature) (c : List Item × List Item) : CExpr P.R.signature :=
  .comp (Cat.cupPorts ws (dualPorts (Cat.ports ws c.1)))
    (.comp (.tensor (Cat.idPorts ws (dualPorts (Cat.ports ws c.1))) (.tensor x (Cat.idPorts ws (Cat.ports ws c.1))))
      (.tensor (Cat.capPorts ws (Cat.ports ws c.1)) (Cat.idPorts ws (Cat.ports ws c.2 ++ Cat.ports ws c.1))))

/-- The pairing of a rotation in the family of discs. -/
def rotPairPiece (c : List Item × List Item) : Section14Composite.Piece P :=
  ⟨.pairing, Cat.capPorts ws (Section14Composite.leafPorts Cat ws (discLetters Cat ws c.1)),
    WordNode.dualWord (discLetters Cat ws c.1) ++ discLetters Cat ws c.1, []⟩

/-- **The disc of a rotation** of the disc `da` of a node by the first part `c.1` of its target items. -/
def rotDiscD (da : Disc Letter (Section14Composite.Piece P)) (c : List Item × List Item) :
    Disc Letter (Section14Composite.Piece P) :=
  .pairing (wrapItems Cat ws da c.1) [] (WordNode.dualWord (discLetters Cat ws c.1))
    (discLetters Cat ws c.2 ++ discLetters Cat ws c.1) (rotPairPiece Cat ws c)

/-- The pairing of a rotation, written out beside the identities of the front. -/
def rotPairC (c : List Item × List Item) : CExpr P.R.signature :=
  .tensor (idL Cat ws []) (.tensor (rotPairPiece Cat ws c).expr (idL Cat ws (discLetters Cat ws c.2 ++ discLetters Cat ws c.1)))

/-- The cap of a rotation in the expansion, beside the identity of the rest. -/
def rotCapT (c : List Item × List Item) : CExpr P.R.signature :=
  .tensor (Cat.capPorts ws (Cat.ports ws c.1)) (Cat.idPorts ws (Cat.ports ws c.2 ++ Cat.ports ws c.1))

theorem flatten_rotDiscD (da : Disc Letter (Section14Composite.Piece P)) (c : List Item × List Item) :
    flatten Cat ws (Disc.term (plusKinds Cat ws) (rotDiscD Cat ws da c)) =
      .comp (flatten Cat ws (Disc.term (plusKinds Cat ws) (wrapItems Cat ws da c.1))) (rotPairC Cat ws c) := rfl

theorem plusVarCount_rotPairC (c : List Item × List Item) : plusVarCount (rotPairC Cat ws c) = 0 := by
  simp [rotPairC, rotPairPiece, plusVarCount, plusVarCount_idL, plusVarCount_capPorts]

theorem plusVarCount_rotCapT (c : List Item × List Item) : plusVarCount (rotCapT Cat ws c) = 0 := by
  simp [rotCapT, plusVarCount, plusVarCount_idPorts, plusVarCount_capPorts]

variable {Cat ws}

set_option maxHeartbeats 1000000 in
/-- **The parts of a rotation by a nonempty list of items simulate its expansion**, where the cups of the wraps and
the pairing agree with the cup and the cap of the expansion as maps and the strings of the items are listed. -/
theorem ptSim_rotate_cons (hA : JoinClosed A) (hne : A.Nonempty) {x : CExpr P.R.signature}
    {kT kD : List PlusVarKey} {da : Disc Letter (Section14Composite.Piece P)} {c : List Item × List Item}
    {it : Item} {rest : List Item} (hc1 : c.1 = it :: rest)
    (hx : PTSim Dt X (Cat.plusProgram ws) A x kT (flatten Cat ws (Disc.term (plusKinds Cat ws) da)) kD)
    (cx : plusVarCount x = kT.length) (cD : plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) da)) = kD.length)
    (hL1 : Cat.Listed (discLetters Cat ws c.1)) (hL2 : Cat.Listed (WordNode.dualWord (discLetters Cat ws c.1)))
    (hcup : FreeOK Dt X (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws c.1)))
      (wrapCupsC Cat ws (firstCupsC Cat ws (itemWrapWord Cat ws it)) rest))
    (hcap : FreeOK Dt X (Cat.plusProgram ws) (rotCapT Cat ws c) (rotPairC Cat ws c)) :
    PTSim Dt X (Cat.plusProgram ws) A (rotTextE Cat ws x c) kT
      (flatten Cat ws (Disc.term (plusKinds Cat ws) (rotDiscD Cat ws da c))) kD := by
  set D0 := flatten Cat ws (Disc.term (plusKinds Cat ws) da) with hD0
  set Xw := itemWrapWord Cat ws it with hXw
  set WC := wrapCupsC Cat ws (firstCupsC Cat ws Xw) rest with hWC
  set Lf := wrapLeft Cat ws Xw rest with hLfd
  set Rf := wrapRight Cat ws (dualStr (plusKinds Cat ws) Xw) rest with hRfd
  have hLf : Lf = WordNode.dualWord (discLetters Cat ws c.1) := by
    rw [hLfd, wrapLeft_eq, hc1, discLetters_cons' Cat ws it rest, dualWord_append']
  have hRf : Rf = discLetters Cat ws c.1 := by
    rw [hRfd, wrapRight_eq, dualStr_eq, hXw, dualWord_dualWord'', hc1, discLetters_cons' Cat ws it rest]
  have cWC : plusVarCount WC = 0 := plusVarCount_wrapCupsC Cat ws _ rest (plusVarCount_firstCupsC Cat ws Xw)
  have hW : CodesTo Dt X (Cat.plusProgram ws) (flatten Cat ws (Disc.term (plusKinds Cat ws) (wrapItems Cat ws da c.1)))
      kD (.comp WC (whC Cat ws Lf Rf D0)) ([] ++ whKeys kD) := by
    rw [hc1, wrapItems_cons]
    exact codesTo_wrapItems Cat ws cD rest _ (firstCupsC Cat ws Xw) Xw (dualStr (plusKinds Cat ws) Xw)
      (plusVarCount_firstCupsC Cat ws Xw) (by rw [flatten_wrap, plusVarCount_wrapStepC, cD])
      (by rw [flatten_wrap]; exact codesTo_wrapFirst Cat ws Xw)
  have cwh : plusVarCount (whC Cat ws Lf Rf D0) = (whKeys kD).length := by
    rw [plusVarCount_whC, cD]; simp
  have hD' : CodesTo Dt X (Cat.plusProgram ws) (flatten Cat ws (Disc.term (plusKinds Cat ws) (rotDiscD Cat ws da c)))
      (kD ++ ([] ++ ([] ++ []))) (.comp WC (.comp (whC Cat ws Lf Rf D0) (rotPairC Cat ws c)))
      ([] ++ (whKeys kD ++ ([] ++ ([] ++ [])))) := by
    rw [flatten_rotDiscD]
    exact (CodesTo.comp hW (CodesTo.refl _ ([] ++ ([] ++ []))) (by rw [plusVarCount_wrapItems, cD])).trans
      (codesTo_comp_assoc Cat ws (by rw [cWC]; rfl) cwh)
  have F3 : FreeOK Dt X (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (Cat.ports ws c.1))) (idL Cat ws Lf) :=
    freeOK_idPorts Cat ws Dt X (by rw [pws_dualPorts, hLf, pws_leafPorts _ hL2]; rfl)
  have F4 : FreeOK Dt X (Cat.plusProgram ws) (Cat.idPorts ws (Cat.ports ws c.1)) (idL Cat ws Rf) :=
    freeOK_idPorts Cat ws Dt X (by rw [hRf, pws_leafPorts _ hL1]; rfl)
  have s1 := ptSim_tensor Dt X _ hA (ptSim_of_freeOK Dt X _ hne F3)
    (ptSim_tensor Dt X _ hA hx (ptSim_of_freeOK Dt X _ hne F4) cx cD)
    (plusVarCount_idPorts Cat ws _) (plusVarCount_idL Cat ws _)
  have s2 := ptSim_comp Dt X _ hA s1
    (ptSim_of_freeOK Dt X _ hne hcap : PTSim Dt X _ A (rotCapT Cat ws c) [] (rotPairC Cat ws c) ([] ++ ([] ++ [])))
    (by simp [plusVarCount, plusVarCount_idPorts, cx]) (by rw [← cwh]; rfl)
  have s3 := ptSim_comp Dt X _ hA (ptSim_of_freeOK Dt X _ hne hcup) s2
    (plusVarCount_cupPorts Cat ws _) cWC
  have s4 := s3.trans_codesTo hD' (by rw [flatten_rotDiscD]; simp only [plusVarCount, plusVarCount_wrapItems, plusVarCount_rotPairC]; simpa using cD)
    (fun k hk => by simpa using hk)
  have e1 : kD ++ ([] ++ ([] ++ [])) = kD := by simp
  have e2 : ([] : List PlusVarKey) ++ ([] ++ (kT ++ []) ++ []) = kT := by simp
  rw [e1, e2] at s4
  exact s4

set_option maxHeartbeats 1000000 in
/-- **The parts of a rotation by no item simulate its expansion**, where the pairing agrees with the cap of the
expansion as maps. -/
theorem ptSim_rotate_nil (hA : JoinClosed A) (hne : A.Nonempty) {x : CExpr P.R.signature}
    {kT kD : List PlusVarKey} {da : Disc Letter (Section14Composite.Piece P)} {c : List Item × List Item}
    (hc1 : c.1 = [])
    (hx : PTSim Dt X (Cat.plusProgram ws) A x kT (flatten Cat ws (Disc.term (plusKinds Cat ws) da)) kD)
    (cx : plusVarCount x = kT.length) (cD : plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) da)) = kD.length)
    (hcap : FreeOK Dt X (Cat.plusProgram ws) (rotCapT Cat ws c) (rotPairC Cat ws c)) :
    PTSim Dt X (Cat.plusProgram ws) A (rotTextE Cat ws x c) kT
      (flatten Cat ws (Disc.term (plusKinds Cat ws) (rotDiscD Cat ws da c))) kD := by
  obtain ⟨c₁, c₂⟩ := c
  simp only at hc1
  subst hc1
  set D0 := flatten Cat ws (Disc.term (plusKinds Cat ws) da) with hD0
  have hD' : CodesTo Dt X (Cat.plusProgram ws)
      (flatten Cat ws (Disc.term (plusKinds Cat ws) (rotDiscD Cat ws da ([], c₂))))
      (kD ++ ([] ++ ([] ++ []))) (.comp (whC Cat ws [] [] D0) (rotPairC Cat ws ([], c₂)))
      (whKeys kD ++ ([] ++ ([] ++ []))) := by
    rw [flatten_rotDiscD]
    exact CodesTo.comp (codesTo_whC_nil Cat ws) (CodesTo.refl _ ([] ++ ([] ++ []))) cD
  have F3 : FreeOK Dt X (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (Cat.ports ws [])))
      (idL Cat ws []) := freeOK_idPorts Cat ws Dt X rfl
  have F4 : FreeOK Dt X (Cat.plusProgram ws) (Cat.idPorts ws (Cat.ports ws [])) (idL Cat ws []) :=
    freeOK_idPorts Cat ws Dt X rfl
  have cwh : plusVarCount (whC Cat ws [] [] D0) = (whKeys kD).length := by
    rw [plusVarCount_whC, cD]; simp
  have s1 := ptSim_tensor Dt X _ hA (ptSim_of_freeOK Dt X _ hne F3)
    (ptSim_tensor Dt X _ hA hx (ptSim_of_freeOK Dt X _ hne F4) cx cD)
    (plusVarCount_idPorts Cat ws _) (plusVarCount_idL Cat ws _)
  have s2 := ptSim_comp Dt X _ hA s1
    (ptSim_of_freeOK Dt X _ hne hcap :
      PTSim Dt X _ A (rotCapT Cat ws ([], c₂)) [] (rotPairC Cat ws ([], c₂)) ([] ++ ([] ++ [])))
    (by simp [plusVarCount, plusVarCount_idPorts, cx]) (by rw [← cwh]; rfl)
  have s3 := ptSim_comp_valueOne_left s2
    (valueOne_identity Dt X _ _ : ValueOne Dt X _ (Cat.cupPorts ws (dualPorts (Cat.ports ws []))))
  have s4 := s3.trans_codesTo hD'
    (by rw [flatten_rotDiscD]; simp only [plusVarCount, plusVarCount_wrapItems, plusVarCount_rotPairC]; simpa using cD)
    (fun k hk => by simpa using hk)
  have e1 : kD ++ ([] ++ ([] ++ [])) = kD := by simp
  have e2 : ([] : List PlusVarKey) ++ ([] ++ (kT ++ []) ++ []) = kT := by simp
  rw [e1, e2] at s4
  exact s4

/-! ## The step at a rotation -/

section Step

variable (Cat ws) (K : RecordKit)

/-- **The parts of a single disc simulate an expansion simulated by the disc.** -/
theorem partsSim_discParts_of {c : Option (CExpr P.R.signature)} {k kd : List PlusVarKey}
    {Δ : Disc Letter (Section14Composite.Piece P)}
    (h : ∀ x, c = some x → PTSim Dt X (Cat.plusProgram ws) A x k (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) kd) :
    PartsSim Cat ws Dt X A c k (discParts Δ) (KeyParts.ofDisc kd) := by
  refine ⟨fun x Δ' hx hΔ => ?_, fun x b hx hb => ?_, fun x t hx ht => ?_⟩
  · simp only [discParts, Option.some.injEq] at hΔ
    subst hΔ
    exact h x hx
  · simp only [discParts, Option.some.injEq] at hb
    subst hb
    exact ptSim_body_of_disc Cat ws Dt X A x k kd Δ (h x hx)
  · simp [discParts] at ht

theorem partsSim_empty {c : Option (CExpr P.R.signature)} {k : List PlusVarKey} (kp : KeyParts) :
    PartsSim Cat ws Dt X A c k ⟨none, none, none⟩ kp :=
  ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

/-- **The facts of the fixed data at a rotation** `.rotate a k`: at the items `c` of the split of the target of the
node `a`, the strings of `c.1` and of their dual are listed, the cups of the wraps by the duals of the items of `c.1`
agree with the cup of the dual ports in the expansion as maps, and the pairing agrees with the cap of the ports
beside the identity of the rest. -/
def RotateFacts (legs : ℕ → Option (List Item × List Item)) (a k : ℕ) : Prop :=
  ∀ la c, legs a = some la → splitItems ws k la.2 = some c →
    Cat.Listed (discLetters Cat ws c.1) ∧ Cat.Listed (WordNode.dualWord (discLetters Cat ws c.1)) ∧
    (∀ it rest, c.1 = it :: rest → FreeOK Dt X (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws c.1)))
      (wrapCupsC Cat ws (firstCupsC Cat ws (itemWrapWord Cat ws it)) rest)) ∧
    FreeOK Dt X (Cat.plusProgram ws) (rotCapT Cat ws c) (rotPairC Cat ws c)

set_option maxHeartbeats 1000000 in
/-- **The step of the simulation at a rotation** (Lemma 14.36): on a joined nonempty set of valuations, with the facts
of the fixed data at the rotation, the parts of `.rotate a k` in the family with seams simulate its expansion. -/
theorem nodeSimStepCI'_rotate {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ} {cands : Bool → List Letter}
    {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
    {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey} (i a k : ℕ)
    (hA : JoinClosed A) (hne : A.Nonempty) (hf : RotateFacts Cat ws (Dt := Dt) (X := X) legs a k) :
    NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i (.rotate a k) := by
  intro _ env penv envK envKP _ _ hcount hsim
  show PartsSim Cat ws Dt X A (Cat.nodePlus ws legT K legs env i (.rotate a k)) (envK a)
    (nodeParts Cat ws legD K legs G penv i (.rotate a k)) (KeyParts.ofDisc (envKP a).disc)
  rcases hda : (penv a).disc with _ | da
  · simp only [nodeParts, hda]
    exact partsSim_empty Cat ws A _
  rcases hl : legs a with _ | la
  · simp only [nodeParts, hda, hl, Option.bind]
    exact partsSim_empty Cat ws A _
  rcases hc : splitItems ws k la.2 with _ | c
  · simp only [nodeParts, hda, hl, hc, Option.bind]
    exact partsSim_empty Cat ws A _
  have hp : nodeParts Cat ws legD K legs G penv i (.rotate a k) = discParts (rotDiscD Cat ws da c) := by
    simp only [nodeParts, hda, hl, hc, Option.bind]
    rfl
  rw [hp]
  refine partsSim_discParts_of Cat ws A fun y hy => ?_
  rcases hxa : env a with _ | x
  · simp [PlusCatalogue.nodePlus, hxa] at hy
  have hy' : y = rotTextE Cat ws x c := by
    simp only [PlusCatalogue.nodePlus, hxa, hl, hc, Option.bind, Option.map, Option.some.injEq] at hy
    rw [← hy]
    rfl
  subst hy'
  have hx := (hsim a).1 x da hxa hda
  have cx := ((hcount a).1 x hxa)
  have cD := ((hcount a).2.1 da hda)
  obtain ⟨hL1, hL2, hcup, hcap⟩ := hf la c hl hc
  rcases hc1 : c.1 with _ | ⟨it, rest⟩
  · exact ptSim_rotate_nil A hA hne hc1 hx cx cD hcap
  · exact ptSim_rotate_cons A hA hne hc1 hx cx cD hL1 hL2 (hcup it rest hc1) hcap

end Step

end SymPlGH.Paper.Section14Record
