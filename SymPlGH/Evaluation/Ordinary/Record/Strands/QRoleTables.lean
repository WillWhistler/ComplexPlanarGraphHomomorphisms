module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTwistTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QRoleValues
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainPrograms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The tables of the matrix parts of the roles of type Q as strand matrices at a twist

See Lemma 17.27.

The letters at a twist of a family of slots with one carrier are the letters of the slots with the carrier restricted
to the twist (`twistLetters_frCfg`). For a guarded role whose letters are read off from the sector-blind matrix part
of its atom at the outer labels of a law path (`hread`), whose twist is read off the positions of the carrier letter
(`hsec`) and whose nonzero entries fit the label paths (`hfit`), the table of the matrix part of the atom at a twist
is the strand matrix of the atom at the letters of that twist (`qM₀TableK_split`, …: the hypothesis `hphys` of
`qM₀C_coupon` at the role).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## The letters of a role at a twist -/

section Twist

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {n : ℕ} {d : ℕ} [NeZero d] {J₀ : Type}

/-- **The letters of a family of slots with one carrier at a twist** are the letters of the slots with the carrier
restricted to the twist. -/
theorem twistLetters_frCfg (isCar : Slot N T.letters T.signature.coupons → Bool)
    (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2) (τ : Fin 2)
    (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) Lp.K)
    {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) {m : ℕ} (sl : Fin m → Slot N T.letters T.signature.coupons)
    (c : Fin m) (l : J₀) (hc : ∀ j, isCar (sl j) = true ↔ j = c) :
    twistLetters c (secF (sl c) (refConfig (List.ofFn t, List.ofFn t) refs).1
        (refConfig (List.ofFn t, List.ofFn t) refs).2.1 (refConfig (List.ofFn t, List.ofFn t) refs).2.2 l) τ
        (fun j => frCfg frL t refs (sl j) l) =
      fun j => frCfg (twFrL isCar secF τ frL) t refs (sl j) l := by
  funext j
  by_cases hj : j = c
  · subst hj
    simp only [twistLetters, twFrL, frCfg, ite_true, (hc j).2 rfl]
  · have h' : isCar (sl j) = false := by
      cases h : isCar (sl j)
      · rfl
      · exact absurd ((hc j).1 h) hj
    simp only [twistLetters, twFrL, frCfg, hj, h', ite_false, Bool.false_eq_true]

end Twist

/-! ## The guarded roles -/

section Roles

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)
  {Kc : KronCoords T.letters J₀} {C : QCoordsK Kc} {kt : ℕ}
  (Ψk : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    Matrix (WordIdx Kc.dim ((withReaders T.signature).output a.1))
      (WordIdx Kc.dim ((withReaders T.signature).input a.1)) ℂ)
  (Bt : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1))
      (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
  (τOf : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      Fin 2)
  (hbb : ∀ t, BitBlocks Kc (Ψk t) C (Bt t) (τOf t))
  (gr₀ : ∀ x, Fin (C.dim₀ x) → G) (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (sOf ρ x) → Fin n)
  (hinj₀ : ∀ x i j, C.lab₀ x i = C.lab₀ x j → gr₀ x i = gr₀ x j → tup₀ x i = tup₀ x j → i = j)
  (κ : Lp.K →+* ℂ)

open scoped Notation.SO_strands Notation.CFG

/-- Atoms of non-plain roles are not plain. -/
theorem notPlain_role (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isPlain k = false)
    (refs : TagRefs) : NotPlainAtom roleOf ((Fin.castAdd T.letters (ρ.coupon k), refs) :
      RefAtom (withReaders T.signature)) := by
  intro c hc
  have e : c = ρ.coupon k := Fin.castAdd_injective _ _ hc.symm
  rw [e, hinj]
  exact hk

include hinj₀ in
/-- **The table of the matrix part of a guarded role at a twist is its strand matrix at the letters of the twist**,
for a role whose strand matrix at any letters is the value of the letters of a family of slots with one carrier
(`hrole`), when its letters are read off from its sector-blind matrix part at the outer labels of the path
(`hread`), the twist is read off the carrier (`hsec`) and its nonzero entries fit the label paths (`hfit`). -/
theorem qM₀TableK_role (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isPlain k = false)
    {m : ℕ} (sl : Fin m → Slot N T.letters T.signature.coupons) (c : Fin m)
    (hc : ∀ j, qCar ρ (sl j) = true ↔ j = c) (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))) (τ : Fin 2)
    (hrole : ∀ y x, atomMatAt ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL)
        frSh plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon k), refs) y x =
      posVal cond pos (fun j => frCfg (twFrL (qCar ρ) secF τ frL) t refs (sl j) (p 0))
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x))
    (hread : ReadOff κ cond pos (fun j => frCfg frL t refs (sl j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) o i =
        secF (sl c) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0) (pos c (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon k), refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon k), refs) := by
  ext y x
  have e := qM₀TableK_eq_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ cond pos c
    (secF (sl c) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0))
    (fun j => frCfg frL t refs (sl j) (p 0)) (Fin.castAdd T.letters (ρ.coupon k), refs) p q hread hsec hfit τ y x
  rw [e, atomMatAtP_eq ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par t (p 0) _
      (notPlain_role ρ roleOf hinj k hk refs), hrole y x]
  congr 1
  exact twistLetters_frCfg (qCar ρ) secF τ frL t refs sl c (p 0) hc

/-- Twisting letters at sector zero leaves them unchanged. -/
theorem twistLetters_zero {m nk : ℕ} {K : Type} [Field K] (c : Fin m) (M : Fin m → Matrix (Fin nk) (Fin nk) K) :
    twistLetters c (fun _ => 0) 0 M = M := by
  funext j
  unfold twistLetters secRestrict
  split_ifs with h
  · subst h
    ext μ ν
    simp
  · rfl

include hinj₀ in
/-- **The table of the matrix part of a guarded role without a carrier at the twist zero is its strand matrix**, for a
role whose strand matrix is the value of the letters of a family of slots none of which is a carrier (`hrole`), when
its letters are read off from its sector-blind matrix part (`hread`), the twist of its nonzero entries is zero
(`hsec`) and its nonzero entries fit the label paths (`hfit`). -/
theorem qM₀TableK_role_zero (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isPlain k = false)
    {m : ℕ} (sl : Fin m → Slot N T.letters T.signature.coupons) (c : Fin m) (hc : ∀ j, qCar ρ (sl j) = false)
    (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hrole : ∀ y x, atomMatAt ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL)
        frSh plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon k), refs) y x =
      posVal cond pos (fun j => frCfg (twFrL (qCar ρ) secF 0 frL) t refs (sl j) (p 0))
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x))
    (hread : ReadOff κ cond pos (fun j => frCfg frL t refs (sl j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → τOf t (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon k), refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon k), refs) := by
  ext y x
  have e := qM₀TableK_eq_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ cond pos c (fun _ => 0)
    (fun j => frCfg frL t refs (sl j) (p 0)) (Fin.castAdd T.letters (ρ.coupon k), refs) p q hread hsec hfit 0 y x
  have hl : (fun j => frCfg (twFrL (qCar ρ) secF 0 frL) t refs (sl j) (p 0)) =
      fun j => frCfg frL t refs (sl j) (p 0) := by
    funext j
    simp only [frCfg, twFrL, hc j, Bool.false_eq_true, ite_false]
  rw [e, twistLetters_zero, atomMatAtP_eq ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par t (p 0) _
      (notPlain_role ρ roleOf hinj k hk refs), hrole y x, hl]

include hinj₀ in
/-- **The table of the matrix part of a split at a twist is its strand matrix at the letters of the twist** (the
hypothesis `hphys` of `qM₀C_coupon` at a split), when its letters are read off from its sector-blind matrix part at
the outer labels of the path (`hread`), the twist is read off the carrier (`hsec`) and its nonzero entries fit the
label paths (`hfit`). -/
theorem qM₀TableK_split (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) (refs : TagRefs)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (hread : ReadOff κ (SplitCond crd (cfgTrX tagTr lineR trXL (.split b) t refs (p 0))) (splitPos crd)
      (fun j => frCfg frL t refs (.split b j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) (p 0) (p (Fin.last _)) o i =
        secF (.split b (if b then 2 else 1)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0)
          (splitPos crd (if b then 2 else 1) (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i)
    (τ : Fin 2) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) := by
  ext y x
  have e := qM₀TableK_eq_posVal (hbb t) crd gr₀ tup₀ (sOf_pos ρ) hinj₀ κ
    (SplitCond crd (cfgTrX tagTr lineR trXL (.split b) t refs (p 0))) (splitPos crd) (if b then 2 else 1)
    (secF (.split b (if b then 2 else 1)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0))
    (fun j => frCfg frL t refs (.split b j) (p 0)) (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) p q hread hsec
    hfit τ y x
  rw [e, atomMatAtP_eq ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par t (p 0) _
      (notPlain_role ρ roleOf hinj (.split b) rfl refs),
    split_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par κ hinj b t refs (p 0) y x]
  congr 1
  exact twistLetters_frCfg (qCar ρ) secF τ frL t refs (fun j => .split b j) _ (p 0) fun j => by
    cases b <;> fin_cases j <;> simp [qCar]

include hinj₀ in
/-- **The table of the matrix part of a cup at a twist is its strand matrix at the letters of the twist** (the
hypothesis `hphys` of `qM₀C_coupon` there), under the hypotheses of `qM₀TableK_role`. -/
theorem qM₀TableK_cup (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) (refs : TagRefs)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b))))) (τ : Fin 2)
    (hread : ReadOff κ (CupCond crd (cfgTrX tagTr lineR trXL (.cup b) t refs (p 0))) (cupPos crd)
      (fun j => frCfg frL t refs (Slot.cup b j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) (p 0) (p (Fin.last _)) o i =
        secF (Slot.cup b (if b then 3 else 2)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0)
          ((cupPos crd) (if b then 3 else 2) (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) :=
  qM₀TableK_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par secF secR Ψk Bt τOf hbb gr₀ tup₀ hinj₀ κ
    hinj (.cup b) rfl (fun j => Slot.cup b j) (if b then 3 else 2)
    (fun j => by cases b <;> fin_cases j <;> simp [qCar]) _ _ refs t p q τ
    (fun y x => cup_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par κ hinj b t refs (p 0) y x)
    hread hsec hfit

include hinj₀ in
/-- **The table of the matrix part of a cap at a twist is its strand matrix at the letters of the twist** (the
hypothesis `hphys` of `qM₀C_coupon` there), under the hypotheses of `qM₀TableK_role`. -/
theorem qM₀TableK_cap (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) (refs : TagRefs)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b))))) (τ : Fin 2)
    (hread : ReadOff κ (CapCond crd (cfgTrX tagTr lineR trXL (.cap b) t refs (p 0))) (capPos crd)
      (fun j => frCfg frL t refs (Slot.cap b j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) (p 0) (p (Fin.last _)) o i =
        secF (Slot.cap b (if b then 1 else 2)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0)
          ((capPos crd) (if b then 1 else 2) (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) :=
  qM₀TableK_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par secF secR Ψk Bt τOf hbb gr₀ tup₀ hinj₀ κ
    hinj (.cap b) rfl (fun j => Slot.cap b j) (if b then 1 else 2)
    (fun j => by cases b <;> fin_cases j <;> simp [qCar]) _ _ refs t p q τ
    (fun y x => cap_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par κ hinj b t refs (p 0) y x)
    hread hsec hfit

include hinj₀ in
/-- **The table of the matrix part of an odd field at a twist is its strand matrix at the letters of the twist** (the
hypothesis `hphys` of `qM₀C_coupon` there), under the hypotheses of `qM₀TableK_role`. -/
theorem qM₀TableK_oddField (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (b : Bool) (refs : TagRefs)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))) (τ : Fin 2)
    (hread : ReadOff κ (OddFieldCond crd (cfgTrX tagTr lineR trXL (.oddF r b) t refs (p 0)) 1) (oddFieldPos crd)
      (fun j => frCfg frL t refs (Slot.oddF r b j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) (p 0) (p (Fin.last _)) o i =
        secF (Slot.oddF r b (3)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0)
          ((oddFieldPos crd) (3) (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) :=
  qM₀TableK_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par secF secR Ψk Bt τOf hbb gr₀ tup₀ hinj₀ κ
    hinj (.oddField r b) rfl (fun j => Slot.oddF r b j) (3)
    (fun j => by cases b <;> fin_cases j <;> simp [qCar]) _ _ refs t p q τ
    (fun y x => oddField_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par κ hinj r b t refs (p 0)
      y x)
    hread hsec hfit

include hinj₀ in
/-- **The table of the matrix part of an odd leaf at a twist is its strand matrix at the letters of the twist** (the
hypothesis `hphys` of `qM₀C_coupon` there), under the hypotheses of `qM₀TableK_role`. -/
theorem qM₀TableK_oddLeaf (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (b : Bool) (refs : TagRefs)
    (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))) (τ : Fin 2)
    (hread : ReadOff κ (OddLeafCond crd (cfgTrX tagTr lineR trXL (.leaf r b) t refs (p 0)) 1) (oddLeafPos crd)
      (fun j => frCfg frL t refs (Slot.leaf r b j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) (p 0) (p (Fin.last _)) o i =
        secF (Slot.leaf r b (1)) (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0)
          ((oddLeafPos crd) (1) (SO _ o) (SO _ i)))
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) p q τ =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) :=
  qM₀TableK_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par secF secR Ψk Bt τOf hbb gr₀ tup₀ hinj₀ κ
    hinj (.oddLeaf r b) rfl (fun j => Slot.leaf r b j) (1)
    (fun j => by cases b <;> fin_cases j <;> simp [qCar]) _ _ refs t p q τ
    (fun y x => oddLeaf_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par κ hinj r b t refs (p 0)
      y x)
    hread hsec hfit

include hinj₀ in
/-- **The table of the matrix part of a copy at the twist zero is its strand matrix** (the hypothesis `hphys` of
`qM₀C_coupon` there at the twist zero), under the hypotheses of `qM₀TableK_role_zero`. -/
theorem qM₀TableK_copy (hinj : ∀ k, roleOf (ρ.coupon k) = k) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.copy)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.copy)))))
    (hread : ReadOff κ (CopyCond crd (cfgTr tagTr t refs)) (copyPos crd)
      (fun j => frCfg frL t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.copy)), refs) :=
  qM₀TableK_role_zero ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par secF secR Ψk Bt τOf hbb gr₀ tup₀
    hinj₀ κ hinj (.copy) rfl (fun j => ![Slot.copyR, Slot.copyC, Slot.copyU] j) 0
    (fun j => by fin_cases j <;> simp [qCar]) _ _ refs t p q
    (fun y x => copy_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par hinj t refs (p 0) y x)
    hread hsec hfit

include hinj₀ in
/-- **The table of the matrix part of an even field at the twist zero is its strand matrix** (the hypothesis `hphys` of
`qM₀C_coupon` there at the twist zero), under the hypotheses of `qM₀TableK_role_zero`. -/
theorem qM₀TableK_evenField (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
    (hread : ReadOff κ (EvenFieldCond crd (cfgTr tagTr t refs) 1) (evenFieldPos crd)
      (fun j => frCfg frL t refs (Slot.even r j) (p 0))
      (fun o i => blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) (p 0)
        (p (Fin.last _)) o i) (fun o => SO _ o) (fun i => SO _ i))
    (hsec : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 →
      τOf t (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) (p 0) (p (Fin.last _)) o i = 0)
    (hfit : ∀ o i, blindM (Ψk t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) (p 0)
        (p (Fin.last _)) o i ≠ 0 → Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i) :
    qM₀TableK (tupFrame₀ C.lab₀ crd (sOf ρ) gr₀ tup₀) κ (QSplitK.ofBlocks (hbb t))
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) p q 0 =
      atomMatAtP ρ roleOf tagTr lineR trXL crd (twFrL (qCar ρ) secF 0 frL) (twFrRL (qCar ρ) secR 0 frRL) frSh
        plainML σc par t (p 0) (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) :=
  qM₀TableK_role_zero ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par secF secR Ψk Bt τOf hbb gr₀ tup₀
    hinj₀ κ hinj (.evenField r) rfl (fun j => Slot.even r j) 0
    (fun j => by fin_cases j <;> simp [qCar]) _ _ refs t p q
    (fun y x => evenField_atomMatAt_posVal ρ roleOf tagTr lineR trXL crd _ _ frSh plainML σc par κ hinj r t refs (p 0)
      y x)
    hread hsec hfit

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
