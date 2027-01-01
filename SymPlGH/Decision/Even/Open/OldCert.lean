module

public import SymPlGH.Decision.Even.Open.OldColumns
public import SymPlGH.Decision.Even.CertComplComp
public import SymPlGH.Even.Direct.AssignmentLaws
public import SymPlGH.Decision.Even.Exist.ReaderDecoders

@[expose] public section

attribute [local simp] Function.swap

/-!
# The normal form of the old content at a passing even certificate

Theorem 42.1 (every allowed state on an old word is a sum of normal-form terms, Lemma 14.20) with the checks
of products, transports and vacua of Section 42 and the collection rule, read in a model of a passing even
certificate: the letters are the oriented table letters, read as remainders through the piece roles; the passages
are those of the roles; the banks and their vacua are those of the bank roles; the generated maps are the readings of
generated maps between the objects of words.

* `certBank`, `certVac`: the currents of a shore and the vacuum of the current of a letter.
* `rGenMap_of_catGens`: a listed generator between two words is a generated map on assignments.
* `cert_nf_laws`: the laws of the old calculus (`NFLaws`) at the certificate, from the role, bank, old-generator and
  completion laws.
* `gammaState_isNF`: the coupon of every completion generator has the normal form (its expansion).
* `oldNF_cert`: **the old content has the normal form** (`OldNF`) at the certificate.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug evenAug_eblk evenAug_nsym evenAug_nrem)

/-! ### Banks and vacua read from the bank roles -/

/-- **The currents of a shore** (`true` the bank of `R`): the letters of the currents of the bank roles. -/
def certBank (B : Cert.BankRoles) (sh : Bool) (M : Letter) : Prop := ∃ m ∈ B.curs, m.1 = sh ∧ m.2.1 = M

/-- **The vacuum of a current**: the entries of the vacuum slot of the current with the letter `M`. -/
def certVac (B : Cert.BankRoles) (mat : ℕ → FM) (M : Letter) (a : ℕ) : ℂ :=
  ((B.curs.find? fun m => decide (m.2.1 = M)).map fun m => mat m.2.2.1 a 0).getD 0

/-- With distinct letters, the vacuum of the letter of a current is the vacuum of that current. -/
theorem certVac_of_mem {B : Cert.BankRoles} (hnd : (B.curs.map fun m => m.2.1).Nodup) (mat : ℕ → FM)
    {m : Cert.BankCur} (hm : m ∈ B.curs) (a : ℕ) : certVac B mat m.2.1 a = mat m.2.2.1 a 0 := by
  have key : ∀ o : Option Cert.BankCur, B.curs.find? (fun m'' => decide (m''.2.1 = m.2.1)) = o →
      (o.map fun m => mat m.2.2.1 a 0).getD 0 = mat m.2.2.1 a 0 := by
    rintro (_ | m') h
    · rw [List.find?_eq_none] at h
      exact absurd (by simp) (h m hm)
    · have hm'1 := List.find?_some h
      have hm'2 := List.mem_of_find?_eq_some h
      simp only [decide_eq_true_eq] at hm'1
      have : m' = m := List.inj_on_of_nodup_map hnd hm'2 hm hm'1
      subst this
      rfl
  exact key _ rfl

/-- The vacuum of a letter `b` of a current with the slot `σ`. -/
theorem certVac_eq {B : Cert.BankRoles} (hnd : (B.curs.map fun m => m.2.1).Nodup) (mat : ℕ → FM)
    {m : Cert.BankCur} (hm : m ∈ B.curs) {bL : Letter} {bs : ℕ} (h2 : m.2.1 = bL) (h3 : m.2.2.1 = bs) (a : ℕ) :
    certVac B mat bL a = mat bs a 0 := by
  rw [← h2, ← h3]; exact certVac_of_mem hnd mat hm a

/-! ### The word of a listed generator -/

section Words

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A}

/-- The general word of the letters of a word, right-nested without a final unit (the word of a listed generator). -/
def cwW (remF : Letter → (evenAug s lay).Rem) : Word → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)
  | [] => .empty
  | [a] => .letter (.inr (remF a))
  | a :: b :: W => .tensor (.letter (.inr (remF a))) (cwW remF (b :: W))

/-- **The word of the codes of a word of table letters** is the right-nested word of their remainders. -/
theorem canonG_remCodes (hn : s.nsym = 0) {Q : Cert.PRoles} (remF : Letter → (evenAug s lay).Rem) :
    ∀ W : Word, (∀ a ∈ W, Q.rem a < s.nrem ∧ (remF a).val = Q.rem a) →
      (evenAug s lay).canonG (Cert.remCodes Q W) = cwW remF W
  | [], _ => rfl
  | [a], hW => by
    obtain ⟨ha, hra⟩ := hW a List.mem_cons_self
    simp only [Cert.remCodes, List.map_cons, List.map_nil, Shape.canonG, rnest, leafO, cwW]
    simp only [Shape.decG0, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Shape.decG, evenAug_nsym, hn,
      Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, evenAug_nrem, ha, Option.elim]
    congr 2
    exact Fin.ext hra.symm
  | a :: b :: W, hW => by
    obtain ⟨ha, hra⟩ := hW a List.mem_cons_self
    have ih := canonG_remCodes hn remF (b :: W) fun c hc => hW c (List.mem_cons_of_mem a hc)
    simp only [Cert.remCodes, Shape.canonG, List.map_cons] at ih ⊢
    rw [rnest_cons _ (by simp), ih]
    simp only [Shape.decG0, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Shape.decG, evenAug_nsym, hn,
      Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, evenAug_nrem, ha, Option.elim, leafO, cwW]
    congr 3
    exact Fin.ext hra.symm

variable (M)

/-- The comparison of the right-nested word of a word with its object (a right unitor on the last letter). -/
def cwIso (remF : Letter → (evenAug s lay).Rem) :
    (W : Word) → Spaces.Words.real (Spaces.Words.gl M.R M.D) (cwW remF W) ⟶ wobj M.R M.D (fun a => .inr (remF a)) W
  | [] => 𝟙 _
  | [_] => M.d.adjoint (ρ_ _).hom
  | a :: b :: W => 𝟙 (Spaces.Words.gl M.R M.D (.inr (remF a))) ⊗ₘ cwIso remF (b :: W)

variable {M}

/-- The identification of a word of remainders with its balanced word is generated. -/
theorem cwIso_generated (remF : Letter → (evenAug s lay).Rem) {G : ∀ X Y : Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem),
      Set (Spaces.Words.real (Spaces.Words.gl M.R M.D) X ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) Y)} :
    ∀ W : Word, Spaces.Words.Generated M.d G (X := cwW remF W) (Y := balWord (fun a => .inr (remF a)) W)
      (cwIso M remF W)
  | [] => Spaces.Words.Generated.id _
  | [_] => Spaces.Words.Generated.adjoint (Spaces.Words.Generated.rightUnitor _)
  | a :: b :: W => Spaces.Words.Generated.tensor (Spaces.Words.Generated.id (.letter (.inr (remF a))))
      (cwIso_generated remF (b :: W))

/-- In a trivial flat reading the object of a word has the size of its realized word. -/
theorem osz_cwW_eq (ht : Cert.TrivFlat M.r) (remF : Letter → (evenAug s lay).Rem) :
    ∀ W : Word, M.r.osz (wobj M.R M.D (fun a => .inr (remF a)) W) =
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (cwW remF W))
  | [] => rfl
  | [a] => by
    show M.r.osz (Spaces.Words.gl M.R M.D (.inr (remF a)) ⊗ 𝟙_ M.C) = _
    rw [Cert.osz_tensor' ht, Cert.osz_unit' ht, mul_one]; rfl
  | a :: b :: W => by
    show M.r.osz (Spaces.Words.gl M.R M.D (.inr (remF a)) ⊗ wobj M.R M.D (fun a => .inr (remF a)) (b :: W)) =
      M.r.osz (Spaces.Words.gl M.R M.D (.inr (remF a)) ⊗ Spaces.Words.real (Spaces.Words.gl M.R M.D) (cwW remF (b :: W)))
    rw [Cert.osz_tensor' ht, Cert.osz_tensor' ht, osz_cwW_eq ht remF (b :: W)]

/-- In a trivial flat reading the identification of a word reads as the identity. -/
theorem read_cwIso (ht : Cert.TrivFlat M.r) (remF : Letter → (evenAug s lay).Rem) :
    ∀ W : Word, M.r.read (cwIso M remF W) =
      fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (cwW remF W)))
  | [] => Cert.read_id' ht _
  | [a] => by
    show M.r.read (M.d.adjoint (ρ_ (Spaces.Words.gl M.R M.D (.inr (remF a)))).hom) = _
    rw [M.d.adjoint_rightUnitor, Cert.read_rightUnitor_inv ht]
    rfl
  | a :: b :: W => by
    show M.r.read (𝟙 (Spaces.Words.gl M.R M.D (.inr (remF a))) ⊗ₘ cwIso M remF (b :: W)) = _
    rw [Cert.read_tensor' ht, Cert.read_id' ht, read_cwIso ht remF (b :: W), ← osz_cwW_eq ht remF (b :: W),
      fkron_fid]
    show _ = fid (M.r.osz (Spaces.Words.gl M.R M.D (.inr (remF a)) ⊗
      Spaces.Words.real (Spaces.Words.gl M.R M.D) (cwW remF (b :: W))))
    rw [Cert.osz_tensor' ht, ← osz_cwW_eq ht remF (b :: W)]

end Words

/-! ### Listed generators as generated maps on assignments -/

section Gen

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {R : Cert.EvenRoles} {Q : Cert.PRoles}

/-- Letters beyond the role letters have dimension zero. -/
theorem roleDim_off {x : ℕ} (hx : ¬ x < R.letters.length) : R.dim x = 0 := by
  simp only [Cert.EvenRoles.dim, Cert.EvenRoles.letter]
  rw [List.getD_eq_default _ _ (by omega)]
  rfl

/-- A letter of nonzero dimension is a listed letter. -/
theorem table_of_dim {x : ℕ} (hx : R.dim x ≠ 0) : x < R.letters.length := by
  by_contra h; exact hx (roleDim_off h)

/-- A generated map between words has a generated transport between equal words with the same
    reading. -/
theorem exists_gen_cast {X₀ X₁ Y₀ Y₁ : Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)} (hX : X₀ = X₁)
    (hY : Y₀ = Y₁) (f : Spaces.Words.real (Spaces.Words.gl M.R M.D) X₀ ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) Y₀)
    (hf : Spaces.Words.Generated M.d Dt.G f) :
    ∃ f' : Spaces.Words.real (Spaces.Words.gl M.R M.D) X₁ ⟶ Spaces.Words.real (Spaces.Words.gl M.R M.D) Y₁,
      Spaces.Words.Generated M.d Dt.G f' ∧ M.r.read f' = M.r.read f := by
  subst hX hY; exact ⟨f, hf, rfl⟩

variable (remF : Letter → (evenAug s lay).Rem)
  (hrem : ∀ a : Letter, a.1 < R.letters.length → (remF a).val = Q.rem a)
  (hlt : ∀ a : Letter, a.1 < R.letters.length → Q.rem a < s.nrem)
  (hdim : ∀ a : Letter, a.1 < R.letters.length → s.dim (Q.rem a) = R.dim a.1)
  (hD : Dt.Matches) (hl : M.ListedChecksAt Dt) (ht : Cert.TrivFlat M.r) (hn : s.nsym = 0) (hk : s.kdim = 1)

include hrem hdim ht hn hk in
/-- The letters of positive dimension are read with their dimension. -/
theorem cert_letter_sizes : LetterSizes M.r M.R M.D (fun a => .inr (remF a)) R.dim := by
  intro a ha
  have hx := table_of_dim ha
  rw [osz_remLetter hn hk, hrem a hx, hdim a hx]

include hrem hlt hdim hD hl ht hn hk

/-- **A listed generator between two words of letters is a generated map on assignments.** -/
theorem rGenMap_of_catGens {X Y : Word} {k : ℕ} (he : (Cert.remCodes Q X, Cert.remCodes Q Y, k) ∈ s.catGens) :
    RGenMap M.R M.D M.d M.r (fun a => .inr (remF a)) R.dim Dt.G X Y
      (fun y x => (evenAug s lay).mat A k (Cert.flatOf (Cert.dimsOf R.dim Y) y) (Cert.flatOf (Cert.dimsOf R.dim X) x)) := by
  have := isEmpty_sym (lay := lay) hn
  by_cases hXY : (∀ a ∈ X, a.1 < R.letters.length) ∧ (∀ a ∈ Y, a.1 < R.letters.length)
  · obtain ⟨hX, hY⟩ := hXY
    have cX := canonG_remCodes (lay := lay) hn remF X fun a ha => ⟨hlt a (hX a ha), hrem a (hX a ha)⟩
    have cY := canonG_remCodes (lay := lay) hn remF Y fun a ha => ⟨hlt a (hY a ha), hrem a (hY a ha)⟩
    obtain ⟨-, -, f, hf⟩ := hl.slots.catGen _ he
    have hgen : Spaces.Words.Generated M.d Dt.G f :=
      Spaces.Words.Generated.gen ((hD.G _ _ f).2 ⟨_, he, rfl, rfl, hf⟩)
    obtain ⟨f', hf', rf'⟩ := exists_gen_cast cX cY f hgen
    refine ⟨M.d.adjoint (cwIso M remF X) ≫ f' ≫ cwIso M remF Y,
      Spaces.Words.Generated.comp (Spaces.Words.Generated.adjoint (cwIso_generated remF X))
        (Spaces.Words.Generated.comp hf' (cwIso_generated remF Y)), fun y x hy hx => ?_⟩
    have hadj : M.r.read (M.d.adjoint (cwIso M remF X)) = fid (M.r.osz (wobj M.R M.D (fun a => .inr (remF a)) X)) := by
      rw [M.r.read_adjoint, read_cwIso ht remF X]
      show fadj (M.r.osz (wobj M.R M.D (fun a => .inr (remF a)) X))
        (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (cwW remF X)))
        (fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (cwW remF X)))) = _
      rw [← osz_cwW_eq ht remF X, fadj_fid]
    have hread : M.r.read (M.d.adjoint (cwIso M remF X) ≫ f' ≫ cwIso M remF Y) = (evenAug s lay).mat A k := by
      rw [Cert.read_comp_fid_right ht _ _ hadj (osz_cwW_eq ht remF X).symm,
        Cert.read_comp_fid_left ht _ _ (read_cwIso ht remF Y) (osz_cwW_eq ht remF Y), rf', hf]
    unfold rv
    rw [hread]
    simp only [nfFlatOf_eq_wordNum]
  · refine RGenMap.zero_of_noValid ?_
    rw [not_and_or] at hXY
    rcases hXY with h | h
    · push Not at h; obtain ⟨a, ha, hna⟩ := h
      exact Or.inl fun x hx => pos_of_valid hx a ha (roleDim_off (Nat.not_lt.2 hna))
    · push Not at h; obtain ⟨a, ha, hna⟩ := h
      exact Or.inr fun y hy => pos_of_valid hy a ha (roleDim_off (Nat.not_lt.2 hna))

end Gen

/-! ### The laws of the old calculus at the certificate -/

section Laws

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM}

/-- **The data of the normal form at a certificate**: the dimensions and passages of the roles, the banks and vacua of
the bank roles, the generated maps of the model read on assignments. -/
abbrev certData (lay : EvenLayout) (M : Model (evenAug s lay) A) (Dt : M.WData) (R : Cert.EvenRoles)
    (B : Cert.BankRoles) (remF : Letter → (evenAug s lay).Rem) : NFData :=
  ⟨R.dim, lay.P, Cert.passR s lay A R, certBank B, certVac B ((evenAug s lay).mat A),
    RGenMap M.R M.D M.d M.r (fun a => .inr (remF a)) R.dim Dt.G⟩

/-- The current at a listed index is the listed current. -/
theorem cur_eq {B : Cert.BankRoles} {k : ℕ} (hk : k < B.curs.length) : B.cur k = B.curs[k] := by
  simp only [Cert.BankRoles.cur]; exact List.getD_eq_getElem _ _ hk

/-- The indices of the product and transport currents of passing bank roles. -/
theorem bankOK_idx {R : Cert.EvenRoles} {B : Cert.BankRoles} (hbok : Cert.bankOK s lay R B = true) :
    (∀ p ∈ B.prods, p.2.2.1 < B.curs.length) ∧ (∀ t ∈ B.trans, t.2.2.1 < B.curs.length) := by
  simp only [Cert.bankOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hprod⟩, -⟩, htr⟩, -⟩, -⟩, -⟩, -⟩ := hbok
  exact ⟨fun p hp => (hprod p hp).1.1.1.2, fun t ht => (htr t ht).1.1.1.2⟩

/-- A valid assignment of a two-letter word is a pair of entries below the two dimensions. -/
theorem valid_pair {dim : ℕ → ℕ} {a b : Letter} {w : List ℕ} (hw : Valid dim [a, b] w) :
    ∃ x y, w = [x, y] ∧ x < dim a.1 ∧ y < dim b.1 :=
  SymPlGH.Record.Direct.valid_pair hw

/-- The flat index of `[x, y]` on a two-letter word is `x · dim b + y`. -/
theorem flatOf_pair (dim : ℕ → ℕ) (a b : Letter) (x y : ℕ) :
    Cert.flatOf (Cert.dimsOf dim [a, b]) [x, y] = x * dim b.1 + y := by
  simp [Cert.flatOf, Cert.dimsOf]

/-- The flat index of a single entry is the entry. -/
alias flatOf_single := SymPlGH.Decision.Even.Exist.flatOf_dims_single

/-- The flat index of the empty list is `0`. -/
theorem flatOf_nil (dim : ℕ → ℕ) : Cert.flatOf (Cert.dimsOf dim []) [] = 0 := rfl

/-- The sum over the assignments of a one-letter word is the sum over the entries below its
    dimension. -/
theorem sumOver_single (dim : ℕ → ℕ) (a : Letter) (f : List ℕ → ℂ) :
    sumOver dim [a] f = ∑ c ∈ range (dim a.1), f [c] := by
  simp only [sumOver]
  rw [Fin.sum_univ_eq_sum_range (fun c => f [c])]

/-- The sum over the assignments of a two-letter word is the double sum over the two dimensions. -/
theorem sumOver_pair (dim : ℕ → ℕ) (a b : Letter) (f : List ℕ → ℂ) :
    sumOver dim [a, b] f = ∑ c ∈ range (dim a.1), ∑ c' ∈ range (dim b.1), f [c, c'] := by
  simp only [sumOver]
  rw [Fin.sum_univ_eq_sum_range (fun c => ∑ i : Fin (dim b.1), f [c, i.val])]
  exact Finset.sum_congr rfl fun c _ => Fin.sum_univ_eq_sum_range (fun c' => f [c, c']) _

variable {M : Model (evenAug s lay) A} {Dt : M.WData} {R : Cert.EvenRoles} {Q : Cert.PRoles} {B : Cert.BankRoles}
  {C : Cert.CpnRoles} {Gr : Cert.GRoles}
  (remF : Letter → (evenAug s lay).Rem)
  (hrem : ∀ a : Letter, a.1 < R.letters.length → (remF a).val = Q.rem a)
  (hlt : ∀ a : Letter, a.1 < R.letters.length → Q.rem a < s.nrem)
  (hdim : ∀ a : Letter, a.1 < R.letters.length → s.dim (Q.rem a) = R.dim a.1)
  (hD : Dt.Matches) (hl : M.ListedChecksAt Dt) (ht : Cert.TrivFlat M.r) (hn : s.nsym = 0) (hk : s.kdim = 1)
  (hR : Cert.RoleLaws s lay A R) (hBk : Cert.BankLaws s lay R B A) (hbok : Cert.bankOK s lay R B = true)
  (hOG : Cert.OGLaws s lay R Q B C Gr A) (hnd : (B.curs.map fun m => m.2.1).Nodup)
include hrem hlt hdim hD hl ht hn hk

include hBk hbok hOG hnd in
/-- **Products of currents** (Theorem 42.1 test 4): `ω_M ⊗ ω_N = R^* ω_{MN}` with `R^*` generated and natural. -/
theorem certProd (sh : Bool) (Mℓ Nℓ : Letter) (hM : certBank B sh Mℓ) (hN : certBank B sh Nℓ) :
    ∃ P, certBank B sh P ∧ ∃ Rs, (certData lay M Dt R B remF).VacRel [Mℓ, Nℓ] [P] Rs := by
  obtain ⟨m₁, hm₁, hs₁, rfl⟩ := hM
  obtain ⟨m₂, hm₂, hs₂, rfl⟩ := hN
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm₂
  obtain ⟨p, hp, hp1, hp2⟩ := hBk.prodCover i hi j hj (by rw [cur_eq hi, cur_eq hj, hs₁, hs₂])
  have hp3 := (bankOK_idx hbok).1 p hp
  have hc1 : B.cur p.1 = B.curs[i] := by rw [hp1, cur_eq hi]
  have hc2 : B.cur p.2.1 = B.curs[j] := by rw [hp2, cur_eq hj]
  have hc3 : B.cur p.2.2.1 = B.curs[p.2.2.1] := cur_eq hp3
  have hs₃ : B.curs[p.2.2.1].1 = sh := by rw [← hc3, hBk.prodShore p hp, hc1, hs₁]
  have hsz := cert_letter_sizes remF hrem hdim ht hn hk
  refine ⟨B.curs[p.2.2.1].2.1, ⟨_, List.getElem_mem hp3, hs₃, rfl⟩,
    fun y x => (evenAug s lay).mat A p.2.2.2.2 (Cert.flatOf (Cert.dimsOf R.dim [B.curs[i].2.1, B.curs[j].2.1]) y)
      (Cert.flatOf (Cert.dimsOf R.dim [B.curs[p.2.2.1].2.1]) x), ?_, fun sh' => ?_, fun w hw => ?_⟩
  · have hRg := hOG.prod p hp
    rw [hc1, hc2, hc3] at hRg
    have g := rGenMap_of_catGens remF hrem hlt hdim hD hl ht hn hk hRg
    refine (RGenMap.adj ht hsz g).congr fun y x hy hx => ?_
    obtain ⟨a, b, rfl, ha, hb⟩ := valid_pair hy
    obtain ⟨c, rfl⟩ : ∃ c, x = [c] := by rcases hx with _ | ⟨_, h⟩; cases h; exact ⟨_, rfl⟩
    have hc : c < R.dim (B.curs[p.2.2.1]).2.1.1 := by rcases hx with _ | ⟨h, _⟩; exact h
    simp only [adjMap, Cert.curWord, List.singleton_append, flatOf_pair, flatOf_single]
    have := hBk.prodAdj p hp (a * R.dim (B.curs[j]).2.1.1 + b) (by rw [hc1, hc2]; nlinarith) c (by rw [hc3]; exact hc)
    rw [this]
  · have := (hBk.prodNat p hp sh').2
    rw [hc1, hc2, hc3] at this
    exact this
  · obtain ⟨a, b, rfl, ha, hb⟩ := valid_pair hw
    have hv := (hBk.prodVac p hp).1 (a * R.dim (B.curs[j]).2.1.1 + b) (by rw [hc1, hc2]; nlinarith)
    rw [hc1, hc2, hc3, nfFmul_apply _ _ (by nlinarith) Nat.one_pos] at hv
    rw [nfFkron_apply (i₁ := a) (i₂ := b) (j₁ := 0) (j₂ := 0) _ _ ha hb Nat.one_pos Nat.one_pos] at hv
    simp only [vacProd, mul_one]
    rw [certVac_of_mem hnd _ hm₁, certVac_of_mem hnd _ hm₂, sumOver_single, ← hv]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [flatOf_pair, flatOf_single, vacProd, mul_one]
    rw [certVac_of_mem hnd _ (List.getElem_mem hp3)]

omit hrem hlt hdim hD hl ht hn hk in
/-- An entry of the Kronecker product of a column with a matrix is the product of the entries. -/
theorem nfFkron_one_col {r₁ r₂ c₂ : ℕ} (A B : FM) {i₁ i₂ j : ℕ} (hi₁ : i₁ < r₁) (hi₂ : i₂ < r₂) (hj : j < c₂) :
    fkron r₁ 1 r₂ c₂ A B (i₁ * r₂ + i₂) j = A i₁ 0 * B i₂ j := by
  have := nfFkron_apply (c₁ := 1) A B hi₁ hi₂ Nat.one_pos hj
  simpa using this

omit hrem hlt hdim hD hl ht hn hk in
/-- Inside the box, the entries of a Kronecker product with a column factor are products of
    entries. -/
theorem nfFkron_col_one {r₁ c₁ r₂ : ℕ} (A B : FM) {i₁ i₂ j : ℕ} (hi₁ : i₁ < r₁) (hi₂ : i₂ < r₂) (hj : j < c₁) :
    fkron r₁ c₁ r₂ 1 A B (i₁ * r₂ + i₂) j = A i₁ j * B i₂ 0 := by
  have := nfFkron_apply (c₂ := 1) A B hi₁ hi₂ hj Nat.one_pos
  simpa using this

omit hrem hlt hdim hD hl ht hn hk in
/-- **The inverse transport moves a vacuum** (Theorem 42.1 test 4, `β_{X,M}(x ⊗ ω_M) = ω_N ⊗ x` with the inverse):
`Σ_c β^{-1}(x₀ a; c x) ω_N(c) = [x₀ = x] ω_M(a)`. -/
theorem trans_key (hBk : Cert.BankLaws s lay R B A) {t : Cert.BankTrans} (htB : t ∈ B.trans) {x₀ a x : ℕ}
    (hx₀ : x₀ < R.dim t.1.1) (ha : a < R.dim (B.cur t.2.1).2.1.1) (hx : x < R.dim t.1.1) :
    ∑ c ∈ range (R.dim (B.cur t.2.2.1).2.1.1), (evenAug s lay).mat A t.2.2.2.2
        (x₀ * R.dim (B.cur t.2.1).2.1.1 + a) (c * R.dim t.1.1 + x) *
        (evenAug s lay).mat A (B.cur t.2.2.1).2.2.1 c 0 =
      (if x₀ = x then 1 else 0) * (evenAug s lay).mat A (B.cur t.2.1).2.2.1 a 0 := by
  set dX := R.dim t.1.1
  set dM := R.dim (B.cur t.2.1).2.1.1
  set dN := R.dim (B.cur t.2.2.1).2.1.1
  set mat := (evenAug s lay).mat A
  set I := x₀ * dM + a with hIdef
  have hI : I < dX * dM := by
    rw [hIdef]; nlinarith [Nat.mul_le_mul_right dM (Nat.succ_le_of_lt hx₀)]
  -- the vacuum `ω_N ⊗ 1` and `1 ⊗ ω_M`
  have s1 : ∑ c ∈ range dN, mat t.2.2.2.2 I (c * dX + x) * mat (B.cur t.2.2.1).2.2.1 c 0 =
      ∑ y ∈ range (dN * dX), mat t.2.2.2.2 I y * fkron dN 1 dX dX (mat (B.cur t.2.2.1).2.2.1) (fid dX) y x := by
    rw [SymPlGH.Decision.Compile.sum_range_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_eq_single x]
    · rw [nfFkron_one_col _ _ (mem_range.1 hc) hx hx]; simp [fid, hx]
    · intro x' hx' hne
      rw [nfFkron_one_col _ _ (mem_range.1 hc) (mem_range.1 hx') hx]; simp [fid, hne]
    · intro h; exact absurd (mem_range.2 hx) h
  have s2 : ∀ y ∈ range (dN * dX), fkron dN 1 dX dX (mat (B.cur t.2.2.1).2.2.1) (fid dX) y x =
      ∑ k ∈ range (dX * dM), mat t.2.2.2.1 y k * fkron dX dX dM 1 (fid dX) (mat (B.cur t.2.1).2.2.1) k x := by
    intro y hy
    rw [← hBk.transVac t htB y (mem_range.1 hy) x hx, nfFmul_apply _ _ (mem_range.1 hy) hx]
  rw [s1, Finset.sum_congr rfl fun y hy => by rw [s2 y hy], ]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have s3 : ∀ k ∈ range (dX * dM), ∑ y ∈ range (dN * dX), mat t.2.2.2.2 I y * (mat t.2.2.2.1 y k *
      fkron dX dX dM 1 (fid dX) (mat (B.cur t.2.1).2.2.1) k x) =
      fid (dX * dM) I k * fkron dX dX dM 1 (fid dX) (mat (B.cur t.2.1).2.2.1) k x := by
    intro k hk
    rw [← (hBk.transInv t htB).2 I hI k (mem_range.1 hk), nfFmul_apply _ _ hI (mem_range.1 hk), Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl s3, Finset.sum_eq_single I]
  · rw [nfFkron_col_one _ _ hx₀ ha hx]; simp [fid, hI, hx₀]
  · intro k _ hne; simp [fid, Ne.symm hne]
  · intro h; exact absurd (mem_range.2 hI) h

include hBk hbok hOG hnd in
/-- **Transports of currents** (Theorem 42.1 test 4): a current `N` of the bank of `R` passes a current `M` of the
bank of `L`, `ω_M ⊗ ω_N = β^{-1}(ω_{N'} ⊗ ω_M)`, with `β^{-1}` generated and natural. -/
theorem certTrans (Mℓ Nℓ : Letter) (hM : certBank B false Mℓ) (hN : certBank B true Nℓ) :
    ∃ N', certBank B true N' ∧ ∃ Bi, (certData lay M Dt R B remF).VacRel [Mℓ, Nℓ] [N', Mℓ] Bi := by
  obtain ⟨m₁, hm₁, hs₁, rfl⟩ := hM
  obtain ⟨m₂, hm₂, hs₂, rfl⟩ := hN
  have hsz := cert_letter_sizes remF hrem hdim ht hn hk
  by_cases hx : m₁.2.1.1 < R.letters.length
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm₂
    obtain ⟨t, htB, ht1, ht2⟩ := hBk.transCover m₁.2.1.1 hx m₁.2.1.2 j hj
    have ht3 := (bankOK_idx hbok).2 t htB
    have hc2 : B.cur t.2.1 = B.curs[j] := by rw [ht2, cur_eq hj]
    have hc3 : B.cur t.2.2.1 = B.curs[t.2.2.1] := cur_eq ht3
    have hs₃ : B.curs[t.2.2.1].1 = true := by rw [← hc3, hBk.transShore t htB, hc2, hs₂]
    have ht1' : t.1 = m₁.2.1 := by rw [ht1]
    refine ⟨B.curs[t.2.2.1].2.1, ⟨_, List.getElem_mem ht3, hs₃, rfl⟩,
      fun y x => (evenAug s lay).mat A t.2.2.2.2 (Cert.flatOf (Cert.dimsOf R.dim [m₁.2.1, B.curs[j].2.1]) y)
        (Cert.flatOf (Cert.dimsOf R.dim [B.curs[t.2.2.1].2.1, m₁.2.1]) x), ?_, fun sh' => ?_, fun w hw => ?_⟩
    · have hBg := hOG.trans t htB
      rw [hc2, hc3, ht1'] at hBg
      have g := rGenMap_of_catGens remF hrem hlt hdim hD hl ht hn hk hBg
      refine (RGenMap.adj ht hsz g).congr fun y x hy hx' => ?_
      obtain ⟨a, b, rfl, ha, hb⟩ := valid_pair hy
      obtain ⟨c, e, rfl, hc, he⟩ := valid_pair hx'
      simp only [adjMap, Cert.curWord, List.cons_append, List.nil_append, flatOf_pair]
      have := hBk.transAdj t htB (a * R.dim (B.curs[j]).2.1.1 + b) (by rw [ht1', hc2]; nlinarith)
        (c * R.dim m₁.2.1.1 + e) (by rw [hc3, ht1']; nlinarith)
      rw [this]
    · have := (hBk.transNat t htB sh').2
      rw [hc2, hc3, ht1'] at this
      exact this
    · obtain ⟨x₀, a, rfl, hx₀, ha⟩ := valid_pair hw
      have key : ∀ x' < R.dim m₁.2.1.1, ∑ c ∈ range (R.dim (B.curs[t.2.2.1]).2.1.1),
          (evenAug s lay).mat A t.2.2.2.2 (x₀ * R.dim (B.curs[j]).2.1.1 + a) (c * R.dim m₁.2.1.1 + x') *
            (evenAug s lay).mat A (B.curs[t.2.2.1]).2.2.1 c 0 =
          (if x₀ = x' then 1 else 0) * (evenAug s lay).mat A (B.curs[j]).2.2.1 a 0 := by
        intro x' hx'
        have := trans_key hBk htB (x₀ := x₀) (a := a) (x := x') (by rw [ht1']; exact hx₀) (by rw [hc2]; exact ha)
          (by rw [ht1']; exact hx')
        rw [ht1', hc2, hc3] at this
        exact this
      show certVac B ((evenAug s lay).mat A) m₁.2.1 x₀ * (certVac B ((evenAug s lay).mat A) (B.curs[j]).2.1 a * 1) =
        sumOver R.dim [(B.curs[t.2.2.1]).2.1, m₁.2.1] _
      rw [certVac_of_mem hnd _ hm₁, certVac_of_mem hnd _ hm₂, sumOver_pair, Finset.sum_comm, mul_one]
      have hsum : ∀ x' ∈ range (R.dim m₁.2.1.1), ∑ c ∈ range (R.dim (B.curs[t.2.2.1]).2.1.1),
          (evenAug s lay).mat A t.2.2.2.2 (Cert.flatOf (Cert.dimsOf R.dim [m₁.2.1, (B.curs[j]).2.1]) [x₀, a])
            (Cert.flatOf (Cert.dimsOf R.dim [(B.curs[t.2.2.1]).2.1, m₁.2.1]) [c, x']) *
            vacProd (certVac B ((evenAug s lay).mat A)) [(B.curs[t.2.2.1]).2.1, m₁.2.1] [c, x'] =
          ((if x₀ = x' then 1 else 0) * (evenAug s lay).mat A (B.curs[j]).2.2.1 a 0) *
            (evenAug s lay).mat A m₁.2.2.1 x' 0 := by
        intro x' hx'
        rw [← key x' (mem_range.1 hx'), Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [flatOf_pair, vacProd, mul_one]
        rw [certVac_of_mem hnd _ (List.getElem_mem ht3), certVac_of_mem hnd _ hm₁]
        ring
      rw [Finset.sum_congr rfl hsum, Finset.sum_eq_single x₀]
      · simp; ring
      · intro x' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_range.2 hx₀) h
  · refine ⟨m₂.2.1, ⟨m₂, hm₂, hs₂, rfl⟩, fun _ _ => 0, RGenMap.zero_of_noValid ?_,
      fun sh' => nfNatural_of_noValid ?_, fun w hw => ?_⟩
    · exact Or.inl fun x hx' => pos_of_valid hx' m₁.2.1 (by simp) (roleDim_off hx)
    · exact Or.inl fun x hx' => pos_of_valid hx' m₁.2.1 (by simp) (roleDim_off hx)
    · exact absurd hw fun h => pos_of_valid h m₁.2.1 (by simp) (roleDim_off hx)

include hOG in
/-- **The coordinate cups of the letters are generated** (Section 42, the cups of the old letters). -/
theorem certCup (a : Letter) : ∃ J : List ℕ → List ℕ → ℂ,
    RGenMap M.R M.D M.d M.r (fun a => .inr (remF a)) R.dim Dt.G [] [a, (a.1, !a.2)] J ∧
      ∀ x y, x < R.dim a.1 → y < R.dim a.1 → J [x, y] [] = if y = x then 1 else 0 := by
  by_cases ha : a.1 < R.letters.length
  · obtain ⟨hmem, hval⟩ := hOG.cup a.1 ha a.2
    refine ⟨_, rGenMap_of_catGens remF hrem hlt hdim hD hl ht hn hk hmem, fun x y hx hy => ?_⟩
    simp only [flatOf_pair, flatOf_nil]
    rw [hval x hx y hy]
    by_cases e : x = y
    · subst e; simp
    · simp [e, Ne.symm e]
  · refine ⟨fun _ _ => 0, RGenMap.zero_of_noValid (Or.inr fun y hy =>
      pos_of_valid hy a (by simp) (roleDim_off ha)), fun x y hx => ?_⟩
    rw [roleDim_off ha] at hx; omega

include hR hBk hbok hOG hnd in
/-- **The laws of the old calculus hold at a passing certificate.** -/
theorem cert_nf_laws : NFLaws (certData lay M Dt R B remF) (List.range R.letters.length) where
  dim_off x hx := roleDim_off (by simpa using hx)
  magic := hR.magic
  mate sh x hx := hR.mate sh x (List.mem_range.1 hx)
  gen_congr h e := RGenMap.congr h e
  gen_id W := RGenMap.id ht (cert_letter_sizes remF hrem hdim ht hn hk) W
  gen_comp hf hg := RGenMap.comp ht (cert_letter_sizes remF hrem hdim ht hn hk) hf hg
  gen_tensor hf hg := RGenMap.tensor ht (cert_letter_sizes remF hrem hdim ht hn hk) hf hg
  gen_adj hf := RGenMap.adj ht (cert_letter_sizes remF hrem hdim ht hn hk) hf
  gen_smul c h := RGenMap.smul c h
  gen_cup a := certCup remF hrem hlt hdim hD hl ht hn hk hOG a
  prod := certProd remF hrem hlt hdim hD hl ht hn hk hBk hbok hOG hnd
  trans := certTrans remF hrem hlt hdim hD hl ht hn hk hBk hbok hOG hnd

end Laws

/-! ### The coupons of the completions -/

section Coupons

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {R : Cert.EvenRoles} {Q : Cert.PRoles} {B : Cert.BankRoles} {Nr : Cert.NRoles}

/-- Inside the box, the Kronecker product with the `1 × 1` identity on the left has the entries of
    `B`. -/
theorem fkron_fid1_left {r c : ℕ} (B : FM) {i j : ℕ} (hi : i < r) (hj : j < c) :
    fkron 1 1 r c (fid 1) B i j = B i j := by
  simp [fkron, fid, hi, hj, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- Inside the box, the Kronecker product with the `1 × 1` identity on the right has the entries of
    `A`. -/
theorem fkron_fid1_right {r c : ℕ} (A : FM) {i j : ℕ} (hi : i < r) (hj : j < c) :
    fkron r c 1 1 A (fid 1) i j = A i j := by
  have := nfFkron_apply (r₂ := 1) (c₂ := 1) A (fid 1) hi Nat.one_pos hj Nat.one_pos
  simpa [fid] using this

/-- The term of the normal form of a listed term `J (ω_B ⊗ ω_A)` of a coupon on the word `W`. -/
def nfOfTerm (mat : ℕ → FM) (dim : ℕ → ℕ) (W : Word) (t : Cert.NFTerm) : NFTerm :=
  ⟨t.2.1.map Prod.fst, t.2.2.map Prod.fst,
    fun y x => mat t.1 (Cert.flatOf (Cert.dimsOf dim W) y) (Cert.flatOf (Cert.dimsOf dim (Cert.termWord t)) x)⟩

/-- The normal form of a term has the term word. -/
theorem nfOfTerm_word (mat : ℕ → FM) (dim : ℕ → ℕ) (W : Word) (t : Cert.NFTerm) :
    (nfOfTerm mat dim W t).word = Cert.termWord t := by
  rcases t with ⟨J, _ | b, _ | a⟩ <;> rfl

variable (remF : Letter → (evenAug s lay).Rem)
  (hrem : ∀ a : Letter, a.1 < R.letters.length → (remF a).val = Q.rem a)
  (hlt : ∀ a : Letter, a.1 < R.letters.length → Q.rem a < s.nrem)
  (hdim : ∀ a : Letter, a.1 < R.letters.length → s.dim (Q.rem a) = R.dim a.1)
  (hD : Dt.Matches) (hl : M.ListedChecksAt Dt) (ht : Cert.TrivFlat M.r) (hn : s.nsym = 0) (hk : s.kdim = 1)
  (hcl : Cert.ComplLaws s R Q lay B Nr A)
include hrem hlt hdim hD hl ht hn hk hcl

/-- **The coupon of every completion generator has the normal form** (for Theorem 42.1): its listed terms, with the
vacua of the currents of the bank roles. -/
theorem gammaState_isNF : ∀ g ∈ Nr.2,
    (certData lay M Dt R B remF).IsNF g.2.1 (gammaState (s := s) (lay := lay) R A g) := by
  intro g hg
  have hnd := hcl.curLetters
  refine ⟨g.2.2.2.map (nfOfTerm ((evenAug s lay).mat A) R.dim g.2.1), fun y hy => ?_, fun τ hτ => ?_⟩
  · have hfy : Cert.flatOf (Cert.dimsOf R.dim g.2.1) y < Cert.wdim R g.2.1 := by
      rw [show Cert.wdim R g.2.1 = (Cert.dimsOf R.dim g.2.1).prod from rfl, nfProd_dimsOf, nfFlatOf_eq_wordNum]
      exact nfWordNum_lt hy
    simp only [gammaState]
    rw [hcl.dec g hg _ hfy, List.map_map]
    congr 1
    refine List.map_congr_left fun t htg => ?_
    obtain ⟨hvB, hvA⟩ := hcl.vac g hg t htg
    simp only [Function.comp_apply, NFTerm.state, nfOfTerm_word]
    rcases t with ⟨J, _ | ⟨bB, sB⟩, _ | ⟨bA, sA⟩⟩
    · simp [Cert.termWord, Cert.vacWord, Cert.vacDim, Cert.vacM, sumOver, vacProd, nfOfTerm, Cert.flatOf, fkron, fid]
    · obtain ⟨m, hm, -, hm2, hm3⟩ := hvA _ rfl
      simp only [Cert.termWord, Cert.vacWord, Option.elim, List.nil_append, Cert.vacDim, one_mul]
      rw [sumOver_single]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [nfOfTerm, vacProd, mul_one, Cert.vacM, Option.elim]
      rw [show Cert.termWord (J, none, some (bA, sA)) = [bA] from rfl, flatOf_single,
        certVac_eq hnd _ hm (bL := bA) (bs := sA) hm2 hm3, fkron_fid1_left _ (by simpa using hc) Nat.one_pos]
    · obtain ⟨m, hm, -, hm2, hm3⟩ := hvB _ rfl
      simp only [Cert.termWord, Cert.vacWord, Option.elim, List.append_nil, Cert.vacDim, mul_one]
      rw [sumOver_single]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [nfOfTerm, vacProd, mul_one, Cert.vacM, Option.elim]
      rw [show Cert.termWord (J, some (bB, sB), none) = [bB] from rfl, flatOf_single,
        certVac_eq hnd _ hm (bL := bB) (bs := sB) hm2 hm3, fkron_fid1_right _ (by simpa using hc) Nat.one_pos]
    · obtain ⟨m, hm, -, hm2, hm3⟩ := hvB _ rfl
      obtain ⟨m', hm', -, hm2', hm3'⟩ := hvA _ rfl
      simp only [Cert.termWord, Cert.vacWord, Option.elim, List.singleton_append, Cert.vacDim]
      rw [sumOver_pair, SymPlGH.Decision.Compile.sum_range_mul]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun c' hc' => ?_
      simp only [nfOfTerm, vacProd, mul_one, Cert.vacM, Option.elim]
      rw [show Cert.termWord (J, some (bB, sB), some (bA, sA)) = [bB, bA] from rfl, flatOf_pair,
        certVac_eq hnd _ hm (bL := bB) (bs := sB) hm2 hm3, certVac_eq hnd _ hm' (bL := bA) (bs := sA) hm2' hm3',
        nfFkron_col_one _ _ (mem_range.1 hc) (mem_range.1 hc') Nat.one_pos]
  · obtain ⟨t, htg, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨hvB, hvA⟩ := hcl.vac g hg t htg
    have hsz := cert_letter_sizes remF hrem hdim ht hn hk
    refine ⟨fun Mℓ hM => ?_, fun Mℓ hM => ?_, ?_, fun sh => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hM
      obtain ⟨m, hm, h1, h2, -⟩ := hvB b hb
      exact ⟨m, hm, h1, h2⟩
    · obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 hM
      obtain ⟨m, hm, h1, h2, -⟩ := hvA b hb
      exact ⟨m, hm, h1, h2⟩
    · rw [show (nfOfTerm ((evenAug s lay).mat A) R.dim g.2.1 t).word = Cert.termWord t from nfOfTerm_word _ _ _ t]
      exact rGenMap_of_catGens remF hrem hlt hdim hD hl ht hn hk (hcl.cat g hg t htg)
    · rw [show (nfOfTerm ((evenAug s lay).mat A) R.dim g.2.1 t).word = Cert.termWord t from nfOfTerm_word _ _ _ t]
      exact hcl.nat g hg t htg sh

end Coupons

/-! ### The normal form at the certificate -/

section NormalForm

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {R : Cert.EvenRoles} {Q : Cert.PRoles} {B : Cert.BankRoles} {C : Cert.CpnRoles} {Gr : Cert.GRoles}
  {Nr : Cert.NRoles}

/-- **The old content has the normal form at a passing even certificate** (Theorem 42.1; Lemma 14.20): every
generated state on an old word of the model is a finite sum of terms `J(ω_B ⊗ ω_A)` with bank vacua and generated
maps natural for the passages of both strands. The inputs are the laws of the certificate: the roles (passages
with the mates), the banks (products, transports, vacua), the old generators (every old map a listed generator),
the completions (names, columns, the coupons of `Γ_e` in normal form), the piece roles (`hrem`, `hlt`, `hdim`), the
names (`hnN`, `htgt`) and the maps `b` (`hbm`), and the model (data matching the shape, the listed checks, the
trivial reference, no symmetric letters). -/
theorem oldNF_cert (remF : Letter → (evenAug s lay).Rem)
    (hrem : ∀ a : Letter, a.1 < R.letters.length → (remF a).val = Q.rem a)
    (hlt : ∀ a : Letter, a.1 < R.letters.length → Q.rem a < s.nrem)
    (hdim : ∀ a : Letter, a.1 < R.letters.length → s.dim (Q.rem a) = R.dim a.1)
    (hD : Dt.Matches) (hl : M.ListedChecksAt Dt) (ht : Cert.TrivFlat M.r) (hn : s.nsym = 0) (hk : s.kdim = 1)
    (hR : Cert.RoleLaws s lay A R) (hBk : Cert.BankLaws s lay R B A) (hbok : Cert.bankOK s lay R B = true)
    (hOG : Cert.OGLaws s lay R Q B C Gr A) (hcl : Cert.ComplLaws s R Q lay B Nr A)
    (hnN : lay.nN ≤ s.nrem) (htgt : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ lay.nN)
    (hbm : ∀ b ∈ s.bmaps, b.1 = 0 ∨ b.2.1 ≠ 0) :
    OldNF R.dim lay.P (Cert.passR s lay A R) (certBank B) (certVac B ((evenAug s lay).mat A))
      (fun Y t => GenState M.R M.D M.r (fun a => .inr (remF a)) R.dim Dt.G Y t)
      (RGenMap M.R M.D M.d M.r (fun a => .inr (remF a)) R.dim Dt.G) := by
  have L := cert_nf_laws remF hrem hlt hdim hD hl ht hn hk hR hBk hbok hOG hcl.curLetters
  have hb : ∀ k : (evenAug s lay).Rem, IsEmpty (Dt.bs.idx (some k) none) := by
    intro k
    refine ⟨fun x => ?_⟩
    obtain ⟨b, hb, h1, h2, -⟩ := hD.bs_to x
    rcases hbm b hb with h3 | h3
    · simp [Shape.ocode] at h1; omega
    · exact h3 (by simpa [Shape.ocode] using h2)
  intro Y t hYt
  by_cases hY : ∀ a ∈ Y, a.1 < R.letters.length
  · exact genState_isNF L remF hrem hdim hcl hD ht hn hk htgt hnN
      (gammaState_isNF remF hrem hlt hdim hD hl ht hn hk hcl) hl hl.unitary hl.isometric hb hY hYt
  · push Not at hY
    obtain ⟨a, ha, hna⟩ := hY
    exact ⟨[], fun y hy => absurd hy (nfNotValid_of_mem ha (roleDim_off (Nat.not_lt.2 hna)) y),
      fun _ h => absurd h List.not_mem_nil⟩

end NormalForm

/-! ### At a passing certificate -/

section Glue

open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- **The remainder of a letter** in the piece roles, read as a remainder of the shape (`0` when it is none). -/
def certRemF (s : Shape) (lay : EvenLayout) (Q : Cert.PRoles) (hpos : 0 < s.nrem) (a : Letter) :
    (evenAug s lay).Rem :=
  if h : Q.rem a < s.nrem then ⟨Q.rem a, h⟩ else ⟨0, hpos⟩

/-- The remainder of a letter read from the certificate is its listed remainder. -/
theorem certRemF_val {s : Shape} {lay : EvenLayout} {Q : Cert.PRoles} {hpos : 0 < s.nrem} {a : Letter}
    (h : Q.rem a < s.nrem) : (certRemF s lay Q hpos a).val = Q.rem a := by
  simp [certRemF, h]

/-- **The bank roles of a passing certificate are well formed** (`bankOK`). -/
theorem bankOK_of_moreT {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM}
    (hv : Cert.evenValid Cert.moreT c cc s = true) (hex : (evenAug s (Cert.layOf s)).Extra A) :
    Cert.bankOK s (Cert.layOf s) (Cert.rolesOf s) (Cert.bankRolesOf s) = true := by
  have hm := Cert.evenValid_more hv
  have hx : ∀ e ∈ s.extra, Cert.PairAt ((evenAug s (Cert.layOf s)).mat A) (evenAug s (Cert.layOf s)).rows
      (evenAug s (Cert.layOf s)).cols e := fun e he =>
    hex e (by rw [Cert.evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  by_contra hok
  have hok' : (Cert.bankOK s (Cert.layOf s) (Cert.rolesOf s) (Cert.bankRolesOf s) &&
      Cert.vacBankB (Cert.bankRolesOf s) (Cert.cpnRolesOf s)) = false := by
    simp [hok]
  have hb : Cert.badId ∈ s.extra := hm Cert.badId (List.mem_append_right _ (by simp [Cert.bankOf, hok']))
  obtain ⟨r, c', F, G, h1, -⟩ := hx Cert.badId hb
  simp [Cert.badId, mres, mstep] at h1

/-- **The old content has the normal form at every passing even certificate** (Theorem 42.1; Lemma 14.20), in the slot
model
of a true sentence: from the checks of `moreQ` (`evenValid`), the literals and the further identities of the
augmented shape, and the passing data of the model. The letters are read through `certRemF`. -/
theorem oldNF_of_moreQ {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    OldNF (Cert.rolesOf s).dim (Cert.layOf s).P (Cert.passR s (Cert.layOf s) A (Cert.rolesOf s))
      (certBank (Cert.bankRolesOf s)) (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A))
      (fun Y t => GenState (Shape.slotModel ha).R (Shape.slotModel ha).D (Shape.slotModel ha).r
        (fun a => .inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)) (Cert.rolesOf s).dim
        (Shape.slotModel ha).slotDt.G Y t)
      (RGenMap (Shape.slotModel ha).R (Shape.slotModel ha).D (Shape.slotModel ha).d (Shape.slotModel ha).r
        (fun a => .inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)) (Cert.rolesOf s).dim
        (Shape.slotModel ha).slotDt.G) := by
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hvP := Cert.evenValid_moreP_of_moreG hvG
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV (Cert.evenValid_moreV_of_moreP hvP))
  have hPc := Cert.pcLaws_of_moreP hvP hlits hex
  obtain ⟨hnN, htgt, -⟩ := Cert.evenValid_names hv
  have hlt : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → (Cert.pRolesOf s).rem a < s.nrem :=
    fun a ha' => (hPc.rem a.1 ha' a.2).1
  refine oldNF_cert (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos) (fun a ha' => certRemF_val (hlt a ha')) hlt
    (fun a ha' => (hPc.rem a.1 ha' a.2).2) hD hl (Shape.slotModel_trivFlat ha hs hok.nsym) hok.nsym hok.kdim
    (Cert.roleLaws_of_moreT hvT hlits hex) (Cert.bankLaws_of_moreT hvT hlits hex).1 (bankOK_of_moreT hvT hex)
    (Cert.ogLaws_of_moreG hvG hlits hex) (Cert.complLaws_of_moreQ hv hlits hex) hnN htgt (Cert.evenValid_bmaps hv)

end Glue

end SymPlGH.Decision.Even.Open
