/-
  Substructural Metainferential Truth (ST_n / TS_n) &
  Dual Substructural Transparent Truth Sequent Calculi (Cut-Free ST_T & Contraction-Free CF_T)

  Standalone `Init`-only Lean 4.36.0 formalization (zero Mathlib, zero sorry,
  zero custom axioms, zero native_decide).
-/

namespace SubstructuralTruth

-- ============================================================================
-- SECTION 1: Strong Kleene (K3) & Exact Integer Lukasiewicz (L3) Algebras
-- ============================================================================

inductive K3 : Type where
  | F : K3
  | M : K3
  | T : K3
  deriving DecidableEq, Repr

def K3.isStrict : K3 → Prop
  | .T => True
  | _  => False

def K3.isTol : K3 → Prop
  | .F => False
  | _  => True

def K3.infoLe (x y : K3) : Prop :=
  x = y ∨ x = .M

def K3.ofBool : Bool → K3
  | false => .F
  | true  => .T

def K3.toBoolRef : K3 → Bool
  | .T => true
  | _  => false

def k3Neg : K3 → K3
  | .F => .T
  | .M => .M
  | .T => .F

def k3And : K3 → K3 → K3
  | .F, _  => .F
  | _, .F  => .F
  | .T, .T => .T
  | _, _   => .M

def k3Or : K3 → K3 → K3
  | .T, _  => .T
  | _, .T  => .T
  | .F, .F => .F
  | _, _   => .M

def k3Imp (x y : K3) : K3 := k3Or (k3Neg x) y

theorem k3Neg_mono {x y : K3} (h : K3.infoLe x y) : K3.infoLe (k3Neg x) (k3Neg y) := by
  cases x <;> cases y <;> simp [K3.infoLe, k3Neg] at h ⊢

theorem k3And_mono {x₁ y₁ x₂ y₂ : K3} (h₁ : K3.infoLe x₁ y₁) (h₂ : K3.infoLe x₂ y₂) :
    K3.infoLe (k3And x₁ x₂) (k3And y₁ y₂) := by
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp [K3.infoLe, k3And] at h₁ h₂ ⊢

theorem k3Or_mono {x₁ y₁ x₂ y₂ : K3} (h₁ : K3.infoLe x₁ y₁) (h₂ : K3.infoLe x₂ y₂) :
    K3.infoLe (k3Or x₁ x₂) (k3Or y₁ y₂) := by
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp [K3.infoLe, k3Or] at h₁ h₂ ⊢

theorem k3Imp_mono {x₁ y₁ x₂ y₂ : K3} (h₁ : K3.infoLe x₁ y₁) (h₂ : K3.infoLe x₂ y₂) :
    K3.infoLe (k3Imp x₁ x₂) (k3Imp y₁ y₂) :=
  k3Or_mono (k3Neg_mono h₁) h₂

theorem k3_ofBool_toBoolRef_infoLe (x : K3) : K3.infoLe x (K3.ofBool x.toBoolRef) := by
  cases x <;> simp [K3.infoLe, K3.ofBool, K3.toBoolRef]

-- Exact integer Lukasiewicz MV arithmetic on G = {0, 1, 2} (M = 2),
-- modeling exact finite-grid Łukasiewicz MV truth arithmetic.

def l3Neg (a : Nat) : Nat := 2 - a
def l3StrongAnd (a b : Nat) : Nat := a + b - 2
def l3StrongOr (a b : Nat) : Nat := min 2 (a + b)
def l3Imp (a b : Nat) : Nat := min 2 (2 - a + b)

theorem l3Neg_le (a : Nat) : l3Neg a ≤ 2 := by unfold l3Neg; omega
theorem l3StrongAnd_le {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2) : l3StrongAnd a b ≤ 2 := by
  unfold l3StrongAnd; omega
theorem l3StrongOr_le (a b : Nat) : l3StrongOr a b ≤ 2 := by unfold l3StrongOr; omega
theorem l3Imp_le (a b : Nat) : l3Imp a b ≤ 2 := by unfold l3Imp; omega

-- ============================================================================
-- SECTION 2: Self-Referential Object Syntax (`Form`, `Name`, `decode`)
-- ============================================================================

inductive Form : Type where
  | atom   : Nat → Form
  | bot    : Form
  | neg    : Form → Form
  | conj   : Form → Form → Form
  | disj   : Form → Form → Form
  | imp    : Form → Form → Form
  | truth  : Form → Form   -- Transparent truth T(quote phi)
  | tLiar  : Form          -- Fixed-point Liar: T(liar) <-> ~T(liar)
  | tCurry : Form          -- Fixed-point Curry: T(curry) <-> (T(curry) -> bot)
  deriving DecidableEq, Repr

/-- Direct naming codes (Heck 2007/2012; Ripley 2012) supporting full quotation
    plus explicit diagonal fixed points for Liar and Curry. -/
inductive Name : Type where
  | quote : Form → Name
  | liar  : Name
  | curry : Name
  deriving DecidableEq, Repr

def Form.T : Name → Form
  | .quote φ => .truth φ
  | .liar    => .tLiar
  | .curry   => .tCurry

def Name.decode : Name → Form
  | .quote φ => φ
  | .liar    => .neg .tLiar
  | .curry   => .imp .tCurry .bot

/-- Formulas without fixed-point paradox names (`tLiar`, `tCurry`); includes all T-free formulas. -/
def Form.classicalSafe : Form → Prop
  | .atom _    => True
  | .bot       => True
  | .neg φ     => φ.classicalSafe
  | .conj φ ψ  => φ.classicalSafe ∧ ψ.classicalSafe
  | .disj φ ψ  => φ.classicalSafe ∧ ψ.classicalSafe
  | .imp φ ψ   => φ.classicalSafe ∧ ψ.classicalSafe
  | .truth φ   => φ.classicalSafe
  | .tLiar     => False
  | .tCurry    => False

/-- Strictly T-free classical propositional formulas. -/
def Form.tFree : Form → Prop
  | .atom _    => True
  | .bot       => True
  | .neg φ     => φ.tFree
  | .conj φ ψ  => φ.tFree ∧ ψ.tFree
  | .disj φ ψ  => φ.tFree ∧ ψ.tFree
  | .imp φ ψ   => φ.tFree ∧ ψ.tFree
  | .truth _   => False
  | .tLiar     => False
  | .tCurry    => False

/-- Pure constant-free (and paradox-free) formulas, used for pure TS emptiness. -/
def Form.pureProp : Form → Prop
  | .atom _    => True
  | .bot       => False
  | .neg φ     => φ.pureProp
  | .conj φ ψ  => φ.pureProp ∧ ψ.pureProp
  | .disj φ ψ  => φ.pureProp ∧ ψ.pureProp
  | .imp φ ψ   => φ.pureProp ∧ ψ.pureProp
  | .truth φ   => φ.pureProp
  | .tLiar     => False
  | .tCurry    => False

theorem Form.tFree_imp_classicalSafe {φ : Form} (h : φ.tFree) : φ.classicalSafe := by
  induction φ with
  | atom _ => trivial
  | bot => trivial
  | neg _ ih => exact ih h
  | conj _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | disj _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | truth _ => exact False.elim h
  | tLiar => exact False.elim h
  | tCurry => exact False.elim h

def evalCL (v : Nat → Bool) : Form → Bool
  | .atom n    => v n
  | .bot       => false
  | .neg φ     => !(evalCL v φ)
  | .conj φ ψ  => (evalCL v φ) && (evalCL v ψ)
  | .disj φ ψ  => (evalCL v φ) || (evalCL v ψ)
  | .imp φ ψ   => (!(evalCL v φ)) || (evalCL v ψ)
  | .truth φ   => evalCL v φ
  | .tLiar     => false
  | .tCurry    => false

def evalK3 (v : Nat → K3) : Form → K3
  | .atom n    => v n
  | .bot       => .F
  | .neg φ     => k3Neg (evalK3 v φ)
  | .conj φ ψ  => k3And (evalK3 v φ) (evalK3 v ψ)
  | .disj φ ψ  => k3Or (evalK3 v φ) (evalK3 v ψ)
  | .imp φ ψ   => k3Imp (evalK3 v φ) (evalK3 v ψ)
  | .truth φ   => evalK3 v φ
  | .tLiar     => .M
  | .tCurry    => .M

def evalL3 (v : Nat → Nat) : Form → Nat
  | .atom n    => v n
  | .bot       => 0
  | .neg φ     => l3Neg (evalL3 v φ)
  | .conj φ ψ  => l3StrongAnd (evalL3 v φ) (evalL3 v ψ)
  | .disj φ ψ  => l3StrongOr (evalL3 v φ) (evalL3 v ψ)
  | .imp φ ψ   => l3Imp (evalL3 v φ) (evalL3 v ψ)
  | .truth φ   => evalL3 v φ
  | .tLiar     => 1
  | .tCurry    => 1

/-- Semantic transparency holds identically for ALL names (quotes, Liar, Curry) in K3. -/
theorem evalK3_transparent (v : Nat → K3) (c : Name) :
    evalK3 v (Form.T c) = evalK3 v c.decode := by
  cases c <;> rfl

/-- Semantic transparency holds identically for ALL names (quotes, Liar, Curry) in L3. -/
theorem evalL3_transparent (v : Nat → Nat) (c : Name) :
    evalL3 v (Form.T c) = evalL3 v c.decode := by
  cases c <;> rfl

theorem evalL3_le_two {v : Nat → Nat} (hv : ∀ n, v n ≤ 2) (φ : Form) : evalL3 v φ ≤ 2 := by
  induction φ with
  | atom n => exact hv n
  | bot => simp [evalL3]
  | neg _ _ => exact l3Neg_le _
  | conj _ _ ih1 ih2 => exact l3StrongAnd_le ih1 ih2
  | disj _ _ _ _ => exact l3StrongOr_le _ _
  | imp _ _ _ _ => exact l3Imp_le _ _
  | truth _ ih => exact ih
  | tLiar => simp [evalL3]
  | tCurry => simp [evalL3]

theorem evalK3_ofBool_eq_evalCL (v : Nat → Bool) {φ : Form} (h : φ.classicalSafe) :
    evalK3 (fun n => K3.ofBool (v n)) φ = K3.ofBool (evalCL v φ) := by
  induction φ with
  | atom n => rfl
  | bot => rfl
  | neg φ ih =>
      simp only [evalK3, evalCL, ih h]
      cases evalCL v φ <;> rfl
  | conj φ ψ ih1 ih2 =>
      simp only [evalK3, evalCL, ih1 h.1, ih2 h.2]
      cases evalCL v φ <;> cases evalCL v ψ <;> rfl
  | disj φ ψ ih1 ih2 =>
      simp only [evalK3, evalCL, ih1 h.1, ih2 h.2]
      cases evalCL v φ <;> cases evalCL v ψ <;> rfl
  | imp φ ψ ih1 ih2 =>
      simp only [evalK3, evalCL, ih1 h.1, ih2 h.2]
      cases evalCL v φ <;> cases evalCL v ψ <;> rfl
  | truth φ ih => exact ih h
  | tLiar => exact False.elim h
  | tCurry => exact False.elim h

theorem evalK3_infoLe_refine (v : Nat → K3) {φ : Form} (h : φ.classicalSafe) :
    K3.infoLe (evalK3 v φ) (K3.ofBool (evalCL (fun n => (v n).toBoolRef) φ)) := by
  rw [← evalK3_ofBool_eq_evalCL (fun n => (v n).toBoolRef) h]
  induction φ with
  | atom n => exact k3_ofBool_toBoolRef_infoLe (v n)
  | bot => exact Or.inl rfl
  | neg _ ih => exact k3Neg_mono (ih h)
  | conj _ _ ih1 ih2 => exact k3And_mono (ih1 h.1) (ih2 h.2)
  | disj _ _ ih1 ih2 => exact k3Or_mono (ih1 h.1) (ih2 h.2)
  | imp _ _ ih1 ih2 => exact k3Imp_mono (ih1 h.1) (ih2 h.2)
  | truth _ ih => exact ih h
  | tLiar => exact False.elim h
  | tCurry => exact False.elim h

theorem evalK3_constM_pureProp {φ : Form} (h : φ.pureProp) :
    evalK3 (fun _ => K3.M) φ = .M := by
  induction φ with
  | atom _ => rfl
  | bot => exact False.elim h
  | neg _ ih => simp [evalK3, ih h, k3Neg]
  | conj _ _ ih1 ih2 => simp [evalK3, ih1 h.1, ih2 h.2, k3And]
  | disj _ _ ih1 ih2 => simp [evalK3, ih1 h.1, ih2 h.2, k3Or]
  | imp _ _ ih1 ih2 => simp [evalK3, ih1 h.1, ih2 h.2, k3Imp, k3Neg, k3Or]
  | truth _ ih => exact ih h
  | tLiar => exact False.elim h
  | tCurry => exact False.elim h

-- ============================================================================
-- SECTION 3: Pillar A — Recursive Metainferential Hierarchy (ST_n / TS_n)
-- ============================================================================

/-- Level-indexed metainferences: `Meta 0 = Form`, `Meta 1 = Sequent`,
    `Meta (n+1) = List (Meta n) × List (Meta n)`. -/
abbrev Meta : Nat → Type
  | 0     => Form
  | n + 1 => List (Meta n) × List (Meta n)

def metaClassicalSafe : {n : Nat} → Meta n → Prop
  | 0,     φ      => φ.classicalSafe
  | _ + 1, (Γ, Δ) => (∀ γ ∈ Γ, metaClassicalSafe γ) ∧ (∀ δ ∈ Δ, metaClassicalSafe δ)

-- Recursive BPS (2020) local satisfaction for `ST_n` and `TS_n` (arbitrary `n : Nat`).
-- At level 0: `ST_0` = Tolerant (`≠ F`), `TS_0` = Strict (`= T`).
-- At level n+1: `ST_{n+1} = TS_n / ST_n`, `TS_{n+1} = ST_n / TS_n`.
mutual
def satST : (n : Nat) → (Nat → K3) → Meta n → Prop
  | 0,     v, φ      => (evalK3 v φ).isTol
  | n + 1, v, (Γ, Δ) => (∀ γ ∈ Γ, satTS n v γ) → (∃ δ ∈ Δ, satST n v δ)

def satTS : (n : Nat) → (Nat → K3) → Meta n → Prop
  | 0,     v, φ      => (evalK3 v φ).isStrict
  | n + 1, v, (Γ, Δ) => (∀ γ ∈ Γ, satST n v γ) → (∃ δ ∈ Δ, satTS n v δ)
end

def satCL : (n : Nat) → (Nat → Bool) → Meta n → Prop
  | 0,     v, φ      => evalCL v φ = true
  | n + 1, v, (Γ, Δ) => (∀ γ ∈ Γ, satCL n v γ) → (∃ δ ∈ Δ, satCL n v δ)

/-- Local lift `ST_n / ST_n` at level `n + 1`: premises AND conclusions evaluated in `ST_n`. -/
def satSTLift (n : Nat) (v : Nat → K3) (M : Meta (n + 1)) : Prop :=
  (∀ γ ∈ M.1, satST n v γ) → (∃ δ ∈ M.2, satST n v δ)

/-- Strong Kleene K3 and LP level-1 satisfaction (control objects). -/
def satK3 (v : Nat → K3) (seq : Meta 1) : Prop :=
  (∀ γ ∈ seq.1, (evalK3 v γ).isStrict) → (∃ δ ∈ seq.2, (evalK3 v δ).isStrict)

def satLP (v : Nat → K3) (seq : Meta 1) : Prop :=
  (∀ γ ∈ seq.1, (evalK3 v γ).isTol) → (∃ δ ∈ seq.2, (evalK3 v δ).isTol)

def validST (n : Nat) (M : Meta n) : Prop := ∀ v : Nat → K3, satST n v M
def validTS (n : Nat) (M : Meta n) : Prop := ∀ v : Nat → K3, satTS n v M
def validCL (n : Nat) (M : Meta n) : Prop := ∀ v : Nat → Bool, satCL n v M
def validSTLift (n : Nat) (M : Meta (n + 1)) : Prop := ∀ v : Nat → K3, satSTLift n v M

/-- Mutual induction: on bivalent valuations `K3.ofBool ∘ v`, `ST_n`, `TS_n`, and `CL_n` coincide. -/
theorem sat_ofBool_iff_satCL (n : Nat) (v : Nat → Bool) :
    ∀ (M : Meta n), metaClassicalSafe M →
      (satST n (fun k => K3.ofBool (v k)) M ↔ satCL n v M) ∧
      (satTS n (fun k => K3.ofBool (v k)) M ↔ satCL n v M) := by
  induction n with
  | zero =>
      intro φ hsafe
      have heq := evalK3_ofBool_eq_evalCL v hsafe
      simp only [satST, satTS, satCL, heq]
      cases evalCL v φ <;> simp [K3.ofBool, K3.isTol, K3.isStrict]
  | succ n ih =>
      intro ⟨Γ, Δ⟩ ⟨hΓ, hΔ⟩
      constructor
      · constructor
        · intro hst hclΓ
          have htsΓ : ∀ γ ∈ Γ, satTS n (fun k => K3.ofBool (v k)) γ := fun γ hγ =>
            (ih γ (hΓ γ hγ)).2.mpr (hclΓ γ hγ)
          obtain ⟨δ, hδ, hstδ⟩ := hst htsΓ
          exact ⟨δ, hδ, (ih δ (hΔ δ hδ)).1.mp hstδ⟩
        · intro hcl htsΓ
          have hclΓ : ∀ γ ∈ Γ, satCL n v γ := fun γ hγ =>
            (ih γ (hΓ γ hγ)).2.mp (htsΓ γ hγ)
          obtain ⟨δ, hδ, hclδ⟩ := hcl hclΓ
          exact ⟨δ, hδ, (ih δ (hΔ δ hδ)).1.mpr hclδ⟩
      · constructor
        · intro hts hclΓ
          have hstΓ : ∀ γ ∈ Γ, satST n (fun k => K3.ofBool (v k)) γ := fun γ hγ =>
            (ih γ (hΓ γ hγ)).1.mpr (hclΓ γ hγ)
          obtain ⟨δ, hδ, htsδ⟩ := hts hstΓ
          exact ⟨δ, hδ, (ih δ (hΔ δ hδ)).2.mp htsδ⟩
        · intro hcl hstΓ
          have hclΓ : ∀ γ ∈ Γ, satCL n v γ := fun γ hγ =>
            (ih γ (hΓ γ hγ)).1.mp (hstΓ γ hγ)
          obtain ⟨δ, hδ, hclδ⟩ := hcl hclΓ
          exact ⟨δ, hδ, (ih δ (hΔ δ hδ)).2.mpr hclδ⟩

/-- Mutual induction under classical refinement `v' := toBoolRef ∘ v`:
    `TS_n(v) → CL_n(v') → ST_n(v)` for EVERY finite level `n : Nat`. -/
theorem sat_refinement_sandwich (n : Nat) (v : Nat → K3) :
    ∀ (M : Meta n), metaClassicalSafe M →
      (satTS n v M → satCL n (fun k => (v k).toBoolRef) M) ∧
      (satCL n (fun k => (v k).toBoolRef) M → satST n v M) := by
  induction n with
  | zero =>
      intro φ hsafe
      have hle := evalK3_infoLe_refine v hsafe
      simp only [satST, satTS, satCL]
      cases hval : evalK3 v φ <;> cases hcl : evalCL (fun k => (v k).toBoolRef) φ <;>
        simp [hval, hcl, K3.infoLe, K3.ofBool, K3.isStrict, K3.isTol] at hle ⊢
  | succ n ih =>
      intro ⟨Γ, Δ⟩ ⟨hΓ, hΔ⟩
      constructor
      · intro hts hclΓ
        have hstΓ : ∀ γ ∈ Γ, satST n v γ := fun γ hγ =>
          (ih γ (hΓ γ hγ)).2 (hclΓ γ hγ)
        obtain ⟨δ, hδ, htsδ⟩ := hts hstΓ
        exact ⟨δ, hδ, (ih δ (hΔ δ hδ)).1 htsδ⟩
      · intro hcl htsΓ
        have hclΓ : ∀ γ ∈ Γ, satCL n (fun k => (v k).toBoolRef) γ := fun γ hγ =>
          (ih γ (hΓ γ hγ)).1 (htsΓ γ hγ)
        obtain ⟨δ, hδ, hclδ⟩ := hcl hclΓ
        exact ⟨δ, hδ, (ih δ (hΔ δ hδ)).2 hclδ⟩

/-- Universal Classical Coincidence Theorem (BPS 2020):
    For EVERY finite level `n : Nat` and every classical-safe metainference `M : Meta n`,
    `ST_n` validity coincides identically with Classical `CL_n` validity! -/
theorem st_cl_coincidence_all_levels (n : Nat) (M : Meta n) (hsafe : metaClassicalSafe M) :
    validST n M ↔ validCL n M := by
  constructor
  · intro hst v
    exact (sat_ofBool_iff_satCL n v M hsafe).1.mp (hst (fun k => K3.ofBool (v k)))
  · intro hcl v
    exact (sat_refinement_sandwich n v M hsafe).2 (hcl (fun k => (v k).toBoolRef))

/-- Pure Propositional `TS_1` Emptiness: ZERO constant-free sequents are valid in `TS_1`. -/
theorem ts1_empty_pure (Γ Δ : List Form)
    (hΓ : ∀ γ ∈ Γ, γ.pureProp) (hΔ : ∀ δ ∈ Δ, δ.pureProp) :
    ¬ validTS 1 (Γ, Δ) := by
  intro hvalid
  have hM := hvalid (fun _ => K3.M)
  have hall : ∀ γ ∈ Γ, satST 0 (fun _ => K3.M) γ := by
    intro γ hγ
    simp only [satST, evalK3_constM_pureProp (hΓ γ hγ), K3.isTol]
  obtain ⟨δ, hδ, hstrict⟩ := hM hall
  simp only [satTS, evalK3_constM_pureProp (hΔ δ hδ), K3.isStrict] at hstrict

-- Recursive Canonical Separation Witnesses for EVERY level `n ≥ 1`

def botMeta : (n : Nat) → Meta (n + 1)
  | 0     => ([], [])
  | n + 1 => ([], [botMeta n])

mutual
def posMeta : (n : Nat) → Form → Meta (n + 1)
  | 0,     φ => ([], [φ])
  | n + 1, φ => ([negMeta n φ], [botMeta n])

def negMeta : (n : Nat) → Form → Meta (n + 1)
  | 0,     φ => ([φ], [])
  | n + 1, φ => ([posMeta n φ], [botMeta n])
end

theorem botMeta_classicalSafe (n : Nat) : metaClassicalSafe (botMeta n) := by
  induction n with
  | zero =>
      constructor
      · intro _ h; exact nomatch h
      · intro _ h; exact nomatch h
  | succ n ih =>
      constructor
      · intro _ h; exact nomatch h
      · intro δ hδ; simp at hδ; subst hδ; exact ih

theorem pos_neg_classicalSafe (n : Nat) (φ : Form) (hφ : φ.classicalSafe) :
    metaClassicalSafe (posMeta n φ) ∧ metaClassicalSafe (negMeta n φ) := by
  induction n with
  | zero =>
      constructor
      · constructor
        · intro _ h; exact nomatch h
        · intro δ hδ; simp at hδ; subst hδ; exact hφ
      · constructor
        · intro γ hγ; simp at hγ; subst hγ; exact hφ
        · intro _ h; exact nomatch h
  | succ n ih =>
      constructor
      · constructor
        · intro γ hγ; simp at hγ; subst hγ; exact ih.2
        · intro δ hδ; simp at hδ; subst hδ; exact botMeta_classicalSafe n
      · constructor
        · intro γ hγ; simp at hγ; subst hγ; exact ih.1
        · intro δ hδ; simp at hδ; subst hδ; exact botMeta_classicalSafe n

theorem botMeta_always_false (n : Nat) (v : Nat → K3) :
    ¬ satST (n + 1) v (botMeta n) ∧ ¬ satTS (n + 1) v (botMeta n) := by
  induction n with
  | zero =>
      constructor
      · intro h; obtain ⟨_, hmem, _⟩ := h (fun _ hm => nomatch hm); exact nomatch hmem
      · intro h; obtain ⟨_, hmem, _⟩ := h (fun _ hm => nomatch hm); exact nomatch hmem
  | succ n ih =>
      constructor
      · intro h
        obtain ⟨δ, hmem, hsat⟩ := h (fun _ hm => nomatch hm)
        simp at hmem; subst hmem
        exact ih.1 hsat
      · intro h
        obtain ⟨δ, hmem, hsat⟩ := h (fun _ hm => nomatch hm)
        simp at hmem; subst hmem
        exact ih.2 hsat

theorem pos_neg_sat_char (n : Nat) (v : Nat → K3) (φ : Form) :
    (satST (n + 1) v (posMeta n φ) ↔ (evalK3 v φ).isTol) ∧
    (satTS (n + 1) v (posMeta n φ) ↔ (evalK3 v φ).isStrict) ∧
    (satST (n + 1) v (negMeta n φ) ↔ ¬ (evalK3 v φ).isStrict) ∧
    (satTS (n + 1) v (negMeta n φ) ↔ ¬ (evalK3 v φ).isTol) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · constructor
        · intro h; obtain ⟨δ, hδ, hs⟩ := h (fun _ hm => nomatch hm)
          simp at hδ; subst hδ; exact hs
        · intro hs _; exact ⟨φ, by simp, hs⟩
      · constructor
        · intro h; obtain ⟨δ, hδ, hs⟩ := h (fun _ hm => nomatch hm)
          simp at hδ; subst hδ; exact hs
        · intro hs _; exact ⟨φ, by simp, hs⟩
      · constructor
        · intro h hs
          obtain ⟨_, hmem, _⟩ := h (fun γ hγ => by simp at hγ; subst hγ; exact hs)
          exact nomatch hmem
        · intro hns hall
          exact False.elim (hns (hall φ (by simp)))
      · constructor
        · intro h ht
          obtain ⟨_, hmem, _⟩ := h (fun γ hγ => by simp at hγ; subst hγ; exact ht)
          exact nomatch hmem
        · intro hnt hall
          exact False.elim (hnt (hall φ (by simp)))
  | succ n ih =>
      have hbot := botMeta_always_false n v
      obtain ⟨h1, h2, h3, h4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · constructor
        · intro h
          cases hv : evalK3 v φ
          · exfalso
            have hnegTS : satTS (n + 1) v (negMeta n φ) := h4.mpr (by simp [hv, K3.isTol])
            obtain ⟨δ, hδ, hsat⟩ := h (fun γ hγ => by simp at hγ; subst hγ; exact hnegTS)
            simp at hδ; subst hδ
            exact hbot.1 hsat
          · trivial
          · trivial
        · intro htol hall
          have hnegTS : satTS (n + 1) v (negMeta n φ) := hall (negMeta n φ) (by simp)
          exact False.elim ((h4.mp hnegTS) htol)
      · constructor
        · intro h
          cases hv : evalK3 v φ
          · exfalso
            have hnegST : satST (n + 1) v (negMeta n φ) := h3.mpr (by simp [hv, K3.isStrict])
            obtain ⟨δ, hδ, hsat⟩ := h (fun γ hγ => by simp at hγ; subst hγ; exact hnegST)
            simp at hδ; subst hδ
            exact hbot.2 hsat
          · exfalso
            have hnegST : satST (n + 1) v (negMeta n φ) := h3.mpr (by simp [hv, K3.isStrict])
            obtain ⟨δ, hδ, hsat⟩ := h (fun γ hγ => by simp at hγ; subst hγ; exact hnegST)
            simp at hδ; subst hδ
            exact hbot.2 hsat
          · trivial
        · intro hstr hall
          have hnegST : satST (n + 1) v (negMeta n φ) := hall (negMeta n φ) (by simp)
          exact False.elim ((h3.mp hnegST) hstr)
      · constructor
        · intro h hstr
          have hposTS : satTS (n + 1) v (posMeta n φ) := h2.mpr hstr
          obtain ⟨δ, hδ, hsat⟩ := h (fun γ hγ => by simp at hγ; subst hγ; exact hposTS)
          simp at hδ; subst hδ
          exact hbot.1 hsat
        · intro hnstr hall
          have hposTS : satTS (n + 1) v (posMeta n φ) := hall (posMeta n φ) (by simp)
          exact False.elim (hnstr (h2.mp hposTS))
      · constructor
        · intro h htol
          have hposST : satST (n + 1) v (posMeta n φ) := h1.mpr htol
          obtain ⟨δ, hδ, hsat⟩ := h (fun γ hγ => by simp at hγ; subst hγ; exact hposST)
          simp at hδ; subst hδ
          exact hbot.2 hsat
        · intro hntol hall
          have hposST : satST (n + 1) v (posMeta n φ) := hall (posMeta n φ) (by simp)
          exact False.elim (hntol (h1.mp hposST))

/-- Level-(n+2) Meta-Explosion witness separating `ST_{n+1}/ST_{n+1}` from `ST_{n+2}`. -/
def witnessExplosion (n : Nat) (φ : Form) : Meta (n + 2) :=
  ([posMeta n φ, negMeta n φ], [botMeta n])

/-- Level-(n+2) Meta-Cut witness separating `ST_{n+1}/ST_{n+1}` from `ST_{n+2}`. -/
def witnessMetaCut : (n : Nat) → Form → Form → Form → Meta (n + 2)
  | 0,     p, q, r => ([([p], [q]), ([q], [r])], [([p], [r])])
  | n + 1, p, q, r =>
      ([([posMeta n p], [posMeta n q]), ([posMeta n q], [posMeta n r])],
       [([posMeta n p], [posMeta n r])])

/-- Strict Hierarchy Separation Theorem (ALL levels `k = n + 1 ≥ 1`):
    `witnessExplosion n (atom 0)` is valid in `CL_{n+2}` and `ST_{n+2}`,
    yet INVALID in `ST_{n+1}/ST_{n+1}` and `TS_{n+2}`! -/
theorem st_hierarchy_strict_separation_all_n (n : Nat) :
    validCL (n + 2) (witnessExplosion n (.atom 0)) ∧
    validST (n + 2) (witnessExplosion n (.atom 0)) ∧
    ¬ validSTLift (n + 1) (witnessExplosion n (.atom 0)) ∧
    ¬ validTS (n + 2) (witnessExplosion n (.atom 0)) := by
  have hsafe : metaClassicalSafe (witnessExplosion n (.atom 0)) := by
    have hpn := pos_neg_classicalSafe n (.atom 0) trivial
    constructor
    · intro γ hγ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact hpn.1
      · exact hpn.2
    · intro δ hδ
      simp only [List.mem_singleton] at hδ; subst hδ
      exact botMeta_classicalSafe n
  have hst : validST (n + 2) (witnessExplosion n (.atom 0)) := by
    intro v hall
    have hch := pos_neg_sat_char n v (.atom 0)
    have hp : (evalK3 v (.atom 0)).isStrict := hch.2.1.mp (hall _ (by simp))
    have hn : ¬ (evalK3 v (.atom 0)).isTol := hch.2.2.2.mp (hall _ (by simp))
    cases hval : v 0 <;> simp [evalK3, hval, K3.isStrict, K3.isTol] at hp hn
  have hcl : validCL (n + 2) (witnessExplosion n (.atom 0)) :=
    (st_cl_coincidence_all_levels (n + 2) _ hsafe).mp hst
  have hnotLift : ¬ validSTLift (n + 1) (witnessExplosion n (.atom 0)) := by
    intro hlift
    have hv := hlift (fun _ => K3.M)
    have hch := pos_neg_sat_char n (fun _ => K3.M) (.atom 0)
    have hbot := botMeta_always_false n (fun _ => K3.M)
    have hall : ∀ γ ∈ (witnessExplosion n (.atom 0)).1, satST (n + 1) (fun _ => K3.M) γ := by
      intro γ hγ
      simp only [witnessExplosion, List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact hch.1.mpr (by simp [evalK3, K3.isTol])
      · exact hch.2.2.1.mpr (by simp [evalK3, K3.isStrict])
    obtain ⟨δ, hδ, hsat⟩ := hv hall
    simp only [witnessExplosion, List.mem_singleton] at hδ; subst hδ
    exact hbot.1 hsat
  have hnotTS : ¬ validTS (n + 2) (witnessExplosion n (.atom 0)) := by
    intro hts
    have hv := hts (fun _ => K3.M)
    have hch := pos_neg_sat_char n (fun _ => K3.M) (.atom 0)
    have hbot := botMeta_always_false n (fun _ => K3.M)
    have hall : ∀ γ ∈ (witnessExplosion n (.atom 0)).1, satST (n + 1) (fun _ => K3.M) γ := by
      intro γ hγ
      simp only [witnessExplosion, List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact hch.1.mpr (by simp [evalK3, K3.isTol])
      · exact hch.2.2.1.mpr (by simp [evalK3, K3.isStrict])
    obtain ⟨δ, hδ, hsat⟩ := hv hall
    simp only [List.mem_singleton] at hδ; subst hδ
    exact hbot.2 hsat
  exact ⟨hcl, hst, hnotLift, hnotTS⟩

/-- Strict Meta-Cut Separation Theorem (ALL levels `k = n + 1 ≥ 1`):
    Level-(n+2) Meta-Cut holds in `CL_{n+2}` and `ST_{n+2}`, yet FAILS in `ST_{n+1}/ST_{n+1}`! -/
theorem st_metacut_separation_all_n (n : Nat) :
    validCL (n + 2) (witnessMetaCut n (.atom 0) (.atom 1) (.atom 2)) ∧
    validST (n + 2) (witnessMetaCut n (.atom 0) (.atom 1) (.atom 2)) ∧
    ¬ validSTLift (n + 1) (witnessMetaCut n (.atom 0) (.atom 1) (.atom 2)) := by
  let v3 : Nat → K3 := fun k => match k with | 0 => .T | 1 => .M | _ => .F
  cases n with
  | zero =>
      have hsafe : metaClassicalSafe (witnessMetaCut 0 (.atom 0) (.atom 1) (.atom 2)) := by
        simp [witnessMetaCut, metaClassicalSafe, Form.classicalSafe]
      have hst : validST 2 (witnessMetaCut 0 (.atom 0) (.atom 1) (.atom 2)) := by
        intro v hall
        refine ⟨([.atom 0], [.atom 2]), by simp, ?_⟩
        intro hp
        have hpT : (evalK3 v (.atom 0)).isStrict := hp (.atom 0) (by simp)
        have h1 : satTS 1 v ([.atom 0], [.atom 1]) := hall _ (by simp)
        have h2 : satTS 1 v ([.atom 1], [.atom 2]) := hall _ (by simp)
        have hpTol : (evalK3 v (.atom 0)).isTol := by
          cases h : evalK3 v (.atom 0) <;> simp [h, K3.isStrict] at hpT <;> simp [K3.isTol]
        obtain ⟨q, hq, hqS⟩ := h1 (fun γ hγ => by simp at hγ; subst hγ; exact hpTol)
        simp at hq; subst hq
        have hqTol : (evalK3 v (.atom 1)).isTol := by
          cases h : evalK3 v (.atom 1) <;> simp [satTS, h, K3.isStrict] at hqS <;> simp [K3.isTol]
        obtain ⟨r, hr, hrS⟩ := h2 (fun γ hγ => by simp at hγ; subst hγ; exact hqTol)
        simp at hr; subst hr
        refine ⟨.atom 2, by simp, ?_⟩
        cases h : evalK3 v (.atom 2) <;> simp [satTS, h, K3.isStrict] at hrS <;> simp [satST, h, K3.isTol]
      have hcl := (st_cl_coincidence_all_levels 2 _ hsafe).mp hst
      have hnotLift : ¬ validSTLift 1 (witnessMetaCut 0 (.atom 0) (.atom 1) (.atom 2)) := by
        intro hlift
        have hv := hlift v3
        have hall : ∀ γ ∈ (witnessMetaCut 0 (.atom 0) (.atom 1) (.atom 2)).1, satST 1 v3 γ := by
          intro γ hγ
          simp only [witnessMetaCut, List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl
          · intro _; exact ⟨.atom 1, by simp, by simp [satST, evalK3, v3, K3.isTol]⟩
          · intro hq
            have hqS := hq (.atom 1) (by simp)
            simp [satTS, evalK3, v3, K3.isStrict] at hqS
        obtain ⟨δ, hδ, hsat⟩ := hv hall
        simp only [witnessMetaCut, List.mem_singleton] at hδ; subst hδ
        obtain ⟨r, hr, hrT⟩ := hsat (fun γ hγ => by simp at hγ; subst hγ; simp [satTS, evalK3, v3, K3.isStrict])
        simp at hr; subst hr
        simp [satST, evalK3, v3, K3.isTol] at hrT
      exact ⟨hcl, hst, hnotLift⟩
  | succ m =>
      have hp0 := (pos_neg_classicalSafe m (.atom 0) trivial).1
      have hp1 := (pos_neg_classicalSafe m (.atom 1) trivial).1
      have hp2 := (pos_neg_classicalSafe m (.atom 2) trivial).1
      have hsafe : metaClassicalSafe (witnessMetaCut (m + 1) (.atom 0) (.atom 1) (.atom 2)) := by
        constructor
        · intro γ hγ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl
          · exact ⟨fun x hx => by simp at hx; subst hx; exact hp0, fun x hx => by simp at hx; subst hx; exact hp1⟩
          · exact ⟨fun x hx => by simp at hx; subst hx; exact hp1, fun x hx => by simp at hx; subst hx; exact hp2⟩
        · intro δ hδ
          simp only [List.mem_singleton] at hδ; subst hδ
          exact ⟨fun x hx => by simp at hx; subst hx; exact hp0, fun x hx => by simp at hx; subst hx; exact hp2⟩
      have hst : validST (m + 3) (witnessMetaCut (m + 1) (.atom 0) (.atom 1) (.atom 2)) := by
        intro v hall
        have c0 := pos_neg_sat_char m v (.atom 0)
        have c1 := pos_neg_sat_char m v (.atom 1)
        have c2 := pos_neg_sat_char m v (.atom 2)
        refine ⟨([posMeta m (.atom 0)], [posMeta m (.atom 2)]), by simp, ?_⟩
        intro hp
        have hpTS : satTS (m + 1) v (posMeta m (.atom 0)) := hp _ (by simp)
        have hpS : (evalK3 v (.atom 0)).isStrict := c0.2.1.mp hpTS
        have hpTol : (evalK3 v (.atom 0)).isTol := by
          cases h : evalK3 v (.atom 0) <;> simp [h, K3.isStrict] at hpS <;> simp [K3.isTol]
        have h1 : satTS (m + 2) v ([posMeta m (.atom 0)], [posMeta m (.atom 1)]) := hall _ (by simp)
        have h2 : satTS (m + 2) v ([posMeta m (.atom 1)], [posMeta m (.atom 2)]) := hall _ (by simp)
        obtain ⟨q, hq, hqTS⟩ := h1 (fun x hx => by simp at hx; subst hx; exact c0.1.mpr hpTol)
        simp at hq; subst hq
        have hqS : (evalK3 v (.atom 1)).isStrict := c1.2.1.mp hqTS
        have hqTol : (evalK3 v (.atom 1)).isTol := by
          cases h : evalK3 v (.atom 1) <;> simp [h, K3.isStrict] at hqS <;> simp [K3.isTol]
        obtain ⟨r, hr, hrTS⟩ := h2 (fun x hx => by simp at hx; subst hx; exact c1.1.mpr hqTol)
        simp at hr; subst hr
        have hrS : (evalK3 v (.atom 2)).isStrict := c2.2.1.mp hrTS
        have hrTol : (evalK3 v (.atom 2)).isTol := by
          cases h : evalK3 v (.atom 2) <;> simp [h, K3.isStrict] at hrS <;> simp [K3.isTol]
        exact ⟨posMeta m (.atom 2), by simp, c2.1.mpr hrTol⟩
      have hcl := (st_cl_coincidence_all_levels (m + 3) _ hsafe).mp hst
      have hnotLift : ¬ validSTLift (m + 2) (witnessMetaCut (m + 1) (.atom 0) (.atom 1) (.atom 2)) := by
        intro hlift
        have hv := hlift v3
        have c0 := pos_neg_sat_char m v3 (.atom 0)
        have c1 := pos_neg_sat_char m v3 (.atom 1)
        have c2 := pos_neg_sat_char m v3 (.atom 2)
        have hall : ∀ γ ∈ (witnessMetaCut (m + 1) (.atom 0) (.atom 1) (.atom 2)).1, satST (m + 2) v3 γ := by
          intro γ hγ
          simp only [witnessMetaCut, List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl
          · intro _
            exact ⟨posMeta m (.atom 1), by simp, c1.1.mpr (by simp [evalK3, v3, K3.isTol])⟩
          · intro hq
            have hqTS := hq (posMeta m (.atom 1)) (by simp)
            have hqS := c1.2.1.mp hqTS
            simp [evalK3, v3, K3.isStrict] at hqS
        obtain ⟨δ, hδ, hsat⟩ := hv hall
        simp only [witnessMetaCut, List.mem_singleton] at hδ; subst hδ
        obtain ⟨r, hr, hrST⟩ := hsat (fun x hx => by
          simp at hx; subst hx
          exact c0.2.1.mpr (by simp [evalK3, v3, K3.isStrict]))
        simp at hr; subst hr
        have hrTol := c2.1.mp hrST
        simp [evalK3, v3, K3.isTol] at hrTol
      exact ⟨hcl, hst, hnotLift⟩

/-- Global Transparent-Truth Hierarchy Theorem (ALL finite levels `k = n + 1 ≥ 1`):
    In `ST_{n+1} + T`, BOTH `posMeta n (.T .liar)` and `negMeta n (.T .liar)` are
    GLOBALLY valid, while `botMeta n` is GLOBALLY invalid; yet `witnessExplosion n (.T .liar)`
    is valid in `ST_{n+2} + T` (pushing the global Cut failure strictly one level higher). -/
theorem global_liar_hierarchy_separation_all_n (n : Nat) :
    validST (n + 1) (posMeta n (.T .liar)) ∧
    validST (n + 1) (negMeta n (.T .liar)) ∧
    (∀ v, ¬ satST (n + 1) v (botMeta n)) ∧
    validST (n + 2) (witnessExplosion n (.T .liar)) ∧
    ¬ validSTLift (n + 1) (witnessExplosion n (.T .liar)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (pos_neg_sat_char n v (.T .liar)).1.mpr (by simp [Form.T, evalK3, K3.isTol])
  · intro v
    exact (pos_neg_sat_char n v (.T .liar)).2.2.1.mpr (by simp [Form.T, evalK3, K3.isStrict])
  · intro v
    exact (botMeta_always_false n v).1
  · intro v hall
    have hp := (pos_neg_sat_char n v (.T .liar)).2.1.mp (hall _ (by simp))
    simp [Form.T, evalK3, K3.isStrict] at hp
  · intro hlift
    have hv := hlift (fun _ => K3.F)
    have hch := pos_neg_sat_char n (fun _ => K3.F) (.T .liar)
    have hall : ∀ γ ∈ (witnessExplosion n (.T .liar)).1, satST (n + 1) (fun _ => K3.F) γ := by
      intro γ hγ
      simp only [witnessExplosion, List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact hch.1.mpr (by simp [Form.T, evalK3, K3.isTol])
      · exact hch.2.2.1.mpr (by simp [Form.T, evalK3, K3.isStrict])
    obtain ⟨δ, hδ, hsat⟩ := hv hall
    simp only [witnessExplosion, List.mem_singleton] at hδ; subst hδ
    exact (botMeta_always_false n (fun _ => K3.F)).1 hsat

-- Explicit Level-1 Control Separation Theorems (CL vs K3 vs LP vs ST_1 vs TS_1)

theorem control_k3_fails_lem :
    ¬ (∀ v, satK3 v ([], [.disj (.atom 0) (.neg (.atom 0))])) := by
  intro h
  obtain ⟨δ, hδ, hS⟩ := h (fun _ => K3.M) (fun _ hm => nomatch hm)
  simp at hδ; subst hδ
  simp [evalK3, k3Neg, k3Or, K3.isStrict] at hS

theorem control_lp_fails_efq :
    ¬ (∀ v, satLP v ([.atom 0, .neg (.atom 0)], [.atom 1])) := by
  intro h
  let v : Nat → K3 := fun n => if n = 0 then .M else .F
  obtain ⟨δ, hδ, hT⟩ := h v (fun γ hγ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl <;> simp [evalK3, v, k3Neg, K3.isTol])
  simp at hδ; subst hδ
  simp [evalK3, v, K3.isTol] at hT

theorem control_lp_fails_mat_mp :
    ¬ (∀ v, satLP v ([.atom 0, .imp (.atom 0) (.atom 1)], [.atom 1])) := by
  intro h
  let v : Nat → K3 := fun n => if n = 0 then .M else .F
  obtain ⟨δ, hδ, hT⟩ := h v (fun γ hγ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl <;> simp [evalK3, v, k3Imp, k3Neg, k3Or, K3.isTol])
  simp at hδ; subst hδ
  simp [evalK3, v, K3.isTol] at hT

theorem control_ts1_fails_id :
    ¬ validTS 1 ([.atom 0], [.atom 0]) := by
  intro h
  exact ts1_empty_pure [.atom 0] [.atom 0]
    (fun γ hγ => by simp at hγ; subst hγ; trivial)
    (fun δ hδ => by simp at hδ; subst hδ; trivial) h

theorem control_st1_validates_lem :
    validST 1 ([], [.disj (.atom 0) (.neg (.atom 0))]) := by
  intro v _
  refine ⟨.disj (.atom 0) (.neg (.atom 0)), by simp, ?_⟩
  cases h : v 0 <;> simp [satST, evalK3, h, k3Neg, k3Or, K3.isTol]

theorem control_st1_validates_efq :
    validST 1 ([.atom 0, .neg (.atom 0)], [.atom 1]) := by
  intro v hall
  have h1 : (evalK3 v (.atom 0)).isStrict := hall (.atom 0) (by simp)
  have h2 : (evalK3 v (.neg (.atom 0))).isStrict := hall (.neg (.atom 0)) (by simp)
  cases h : v 0 <;> simp [evalK3, h, k3Neg, K3.isStrict] at h1 h2

theorem control_st1_validates_mat_mp :
    validST 1 ([.atom 0, .imp (.atom 0) (.atom 1)], [.atom 1]) := by
  intro v hall
  have h1 : (evalK3 v (.atom 0)).isStrict := hall (.atom 0) (by simp)
  have h2 : (evalK3 v (.imp (.atom 0) (.atom 1))).isStrict := hall (.imp (.atom 0) (.atom 1)) (by simp)
  refine ⟨.atom 1, by simp, ?_⟩
  cases ha : v 0 <;> cases hb : v 1 <;>
    simp [satST, evalK3, ha, hb, k3Imp, k3Neg, k3Or, K3.isStrict, K3.isTol] at h1 h2 ⊢

/-- Concrete level-2 Cut separation (`ST_1/ST_1` vs `ST_2`). -/
theorem sep_level2_cut_st1_vs_st2 :
    validCL 2 (witnessMetaCut 0 (.atom 0) (.atom 1) (.atom 2)) ∧
    validST 2 (witnessMetaCut 0 (.atom 0) (.atom 1) (.atom 2)) ∧
    ¬ validSTLift 1 (witnessMetaCut 0 (.atom 0) (.atom 1) (.atom 2)) :=
  st_metacut_separation_all_n 0

/-- Concrete level-3 Meta-Cut separation (`ST_2/ST_2` vs `ST_3`). -/
theorem sep_level3_metacut_st2_vs_st3 :
    validCL 3 (witnessMetaCut 1 (.atom 0) (.atom 1) (.atom 2)) ∧
    validST 3 (witnessMetaCut 1 (.atom 0) (.atom 1) (.atom 2)) ∧
    ¬ validSTLift 2 (witnessMetaCut 1 (.atom 0) (.atom 1) (.atom 2)) :=
  st_metacut_separation_all_n 1

/-- Concrete level-4 Meta-Meta-Cut separation (`ST_3/ST_3` vs `ST_4`). -/
theorem sep_level4_metametacut_st3_vs_st4 :
    validCL 4 (witnessMetaCut 2 (.atom 0) (.atom 1) (.atom 2)) ∧
    validST 4 (witnessMetaCut 2 (.atom 0) (.atom 1) (.atom 2)) ∧
    ¬ validSTLift 3 (witnessMetaCut 2 (.atom 0) (.atom 1) (.atom 2)) :=
  st_metacut_separation_all_n 2

-- Universal Internal Validity Revenge Collapse vs. Stratified Immunity

/-- Universal Level-Collapsed Internal Validity Revenge Impossibility:
    Over ANY truth-value space `V` (deterministic matrix OR non-deterministic Nmatrix
    of any cardinality `N ≥ 2`), adding an internal validity operator `ValRel` with
    (1) Level-Collapsed Strict Capture, (2) ST-Detachment, and (3) Validity-Curry `c ∈ Val(c, ⊥)`
    is UNCONDITIONALLY INCONSISTENT (`False`). -/
theorem level_collapsed_val_impossible
    {V : Type} (S T : V → Prop) (f : V) (hf : ¬ T f)
    (ValRel : V → V → V → Prop)
    (hCapture : ∀ x y z, (S x → T y) → ValRel x y z → S z)
    (hDetach  : ∀ x y z, ValRel x y z → S z → S x → T y)
    (c : V) (hvCurry : ValRel c f c) : False := by
  have hnotSc : ¬ S c := fun hSc => hf (hDetach c f c hvCurry hSc hSc)
  have hSc : S c := hCapture c f c (fun h => False.elim (hnotSc h)) hvCurry
  exact hnotSc hSc

/-- Stratified Internal Validity Immunity:
    Keeping Capture stratified into Tolerant (`K3.isTol`) while Detachment requires Strict
    (`K3.isStrict`) is CONSISTENT and non-trivial (`k3Imp .T .T` strictly true, `k3Imp .T .F`
    strictly false) over `K3` even WITH an explicit Validity-Curry fixed point `M`. -/
theorem stratified_val_consistent :
    (¬ K3.F.isTol) ∧
    (k3Imp .T .T).isStrict ∧
    (¬ (k3Imp .T .F).isTol) ∧
    (∀ x y : K3, (x.isStrict → y.isTol) → (k3Imp x y).isTol) ∧
    (∀ x y : K3, (k3Imp x y).isStrict → x.isStrict → y.isTol) ∧
    (∃ c : K3, k3Imp c .F = c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨.M, rfl⟩⟩
  · simp [K3.isTol]
  · simp [k3Imp, k3Neg, k3Or, K3.isStrict]
  · simp [k3Imp, k3Neg, k3Or, K3.isTol]
  · intro x y h
    cases x <;> cases y <;> simp [k3Imp, k3Neg, k3Or, K3.isStrict, K3.isTol] at h ⊢
  · intro x y h1 h2
    cases x <;> cases y <;> simp [k3Imp, k3Neg, k3Or, K3.isStrict, K3.isTol] at h1 h2 ⊢

-- ============================================================================
-- SECTION 4: Pillar B1 — Cut-Free Strict-Tolerant Transparent Truth (`STDeriv`)
-- ============================================================================

/-- Cut-Free Strict-Tolerant Transparent Truth Sequent Calculus (`ST_T`, Ripley 2012).
    Includes structural Weakening/Contraction/Exchange (via `structL`/`structR`),
    full classical operational rules, and uniform Transparent Truth (`tL`/`tR`)
    covering quoted sentences, explicit Liar, and explicit Curry — WITHOUT Cut. -/
inductive STDeriv : List Form → List Form → Prop where
  | id      {φ} : STDeriv [φ] [φ]
  | botL        : STDeriv [.bot] []
  | structL {Γ₁ Γ₂ Δ} : (∀ x, x ∈ Γ₁ → x ∈ Γ₂) → STDeriv Γ₁ Δ → STDeriv Γ₂ Δ
  | structR {Γ Δ₁ Δ₂} : (∀ x, x ∈ Δ₁ → x ∈ Δ₂) → STDeriv Γ Δ₁ → STDeriv Γ Δ₂
  | negL    {φ Γ Δ} : STDeriv Γ (φ :: Δ) → STDeriv (.neg φ :: Γ) Δ
  | negR    {φ Γ Δ} : STDeriv (φ :: Γ) Δ → STDeriv Γ (.neg φ :: Δ)
  | conjL   {φ ψ Γ Δ} : STDeriv (φ :: ψ :: Γ) Δ → STDeriv (.conj φ ψ :: Γ) Δ
  | conjR   {φ ψ Γ Δ} : STDeriv Γ (φ :: Δ) → STDeriv Γ (ψ :: Δ) → STDeriv Γ (.conj φ ψ :: Δ)
  | disjL   {φ ψ Γ Δ} : STDeriv (φ :: Γ) Δ → STDeriv (ψ :: Γ) Δ → STDeriv (.disj φ ψ :: Γ) Δ
  | disjR   {φ ψ Γ Δ} : STDeriv Γ (φ :: ψ :: Δ) → STDeriv Γ (.disj φ ψ :: Δ)
  | impL    {φ ψ Γ Δ} : STDeriv Γ (φ :: Δ) → STDeriv (ψ :: Γ) Δ → STDeriv (.imp φ ψ :: Γ) Δ
  | impR    {φ ψ Γ Δ} : STDeriv (φ :: Γ) (ψ :: Δ) → STDeriv Γ (.imp φ ψ :: Δ)
  | tL      {c : Name} {Γ Δ} : STDeriv (c.decode :: Γ) Δ → STDeriv (Form.T c :: Γ) Δ
  | tR      {c : Name} {Γ Δ} : STDeriv Γ (c.decode :: Δ) → STDeriv Γ (Form.T c :: Δ)

/-- `ST_T + Cut`: Identical to `STDeriv` plus unrestricted `Cut`. -/
inductive STDerivCut : List Form → List Form → Prop where
  | ofST {Γ Δ} : STDeriv Γ Δ → STDerivCut Γ Δ
  | cut  {φ Γ Δ} : STDerivCut Γ (φ :: Δ) → STDerivCut (φ :: Γ) Δ → STDerivCut Γ Δ

-- Explicit derived structural rules in `STDeriv` (Weakening, Contraction, Exchange)
theorem STDeriv.wL {φ Γ Δ} (h : STDeriv Γ Δ) : STDeriv (φ :: Γ) Δ :=
  STDeriv.structL (fun _ hx => List.mem_cons_of_mem φ hx) h

theorem STDeriv.wR {φ Γ Δ} (h : STDeriv Γ Δ) : STDeriv Γ (φ :: Δ) :=
  STDeriv.structR (fun _ hx => List.mem_cons_of_mem φ hx) h

theorem STDeriv.cL {φ Γ Δ} (h : STDeriv (φ :: φ :: Γ) Δ) : STDeriv (φ :: Γ) Δ :=
  STDeriv.structL (fun x hx => by
    simp only [List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr hx) h

theorem STDeriv.cR {φ Γ Δ} (h : STDeriv Γ (φ :: φ :: Δ)) : STDeriv Γ (φ :: Δ) :=
  STDeriv.structR (fun x hx => by
    simp only [List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr hx) h

/-- Soundness of `STDeriv` with respect to Strong Kleene `ST_1` semantics. -/
theorem stDeriv_sound {Γ Δ : List Form} (h : STDeriv Γ Δ) : validST 1 (Γ, Δ) := by
  induction h with
  | @id φ =>
      intro v hall
      have hS : (evalK3 v φ).isStrict := hall φ (by simp)
      refine ⟨φ, by simp, ?_⟩
      cases hx : evalK3 v φ <;> simp [hx, K3.isStrict] at hS <;> simp [satST, hx, K3.isTol]
  | botL =>
      intro v hall
      have hS := hall .bot (by simp)
      simp [satTS, evalK3, K3.isStrict] at hS
  | structL hsub _ ih =>
      intro v hall
      exact ih v (fun γ hγ => hall γ (hsub γ hγ))
  | structR hsub _ ih =>
      intro v hall
      obtain ⟨δ, hδ, hT⟩ := ih v hall
      exact ⟨δ, hsub δ hδ, hT⟩
  | @negL φ Γ Δ _ ih =>
      intro v hall
      have hnegS : (evalK3 v (.neg φ)).isStrict := hall (.neg φ) List.mem_cons_self
      have hΓ : ∀ γ ∈ Γ, satTS 0 v γ := fun γ hγ => hall γ (List.mem_cons_of_mem _ hγ)
      obtain ⟨δ, hδ, hT⟩ := ih v hΓ
      simp only [List.mem_cons] at hδ
      rcases hδ with hEq | hδ
      · exfalso
        rw [hEq] at hT
        cases hx : evalK3 v φ <;> simp [satST, evalK3, hx, k3Neg, K3.isStrict, K3.isTol] at hnegS hT
      · exact ⟨δ, hδ, hT⟩
  | @negR φ Γ Δ _ ih =>
      intro v hall
      cases hx : evalK3 v φ
      · exact ⟨.neg φ, List.mem_cons_self, by simp [satST, evalK3, hx, k3Neg, K3.isTol]⟩
      · exact ⟨.neg φ, List.mem_cons_self, by simp [satST, evalK3, hx, k3Neg, K3.isTol]⟩
      · have hall' : ∀ γ ∈ φ :: Γ, satTS 0 v γ := by
          intro γ hγ
          simp only [List.mem_cons] at hγ
          rcases hγ with rfl | hγ
          · simp [satTS, hx, K3.isStrict]
          · exact hall γ hγ
        obtain ⟨δ, hδ, hT⟩ := ih v hall'
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hT⟩
  | @conjL φ ψ Γ Δ _ ih =>
      intro v hall
      have hAB : (evalK3 v (.conj φ ψ)).isStrict := hall (.conj φ ψ) List.mem_cons_self
      have hφψ : (evalK3 v φ).isStrict ∧ (evalK3 v ψ).isStrict := by
        cases h1 : evalK3 v φ <;> cases h2 : evalK3 v ψ <;>
          simp [evalK3, h1, h2, k3And, K3.isStrict] at hAB ⊢
      refine ih v (fun γ hγ => ?_)
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | rfl | hγ
      · exact hφψ.1
      · exact hφψ.2
      · exact hall γ (List.mem_cons_of_mem _ hγ)
  | @conjR φ ψ Γ Δ _ _ ih1 ih2 =>
      intro v hall
      obtain ⟨δ₁, hδ₁, hT₁⟩ := ih1 v hall
      obtain ⟨δ₂, hδ₂, hT₂⟩ := ih2 v hall
      simp only [List.mem_cons] at hδ₁ hδ₂
      rcases hδ₁ with hEq1 | hδ₁
      · rcases hδ₂ with hEq2 | hδ₂
        · rw [hEq1] at hT₁; rw [hEq2] at hT₂
          refine ⟨.conj φ ψ, List.mem_cons_self, ?_⟩
          cases h1 : evalK3 v φ <;> cases h2 : evalK3 v ψ <;>
            simp [satST, evalK3, h1, h2, k3And, K3.isTol] at hT₁ hT₂ ⊢
        · exact ⟨δ₂, List.mem_cons_of_mem _ hδ₂, hT₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hδ₁, hT₁⟩
  | @disjL φ ψ Γ Δ _ _ ih1 ih2 =>
      intro v hall
      have hAB : (evalK3 v (.disj φ ψ)).isStrict := hall (.disj φ ψ) List.mem_cons_self
      have hφψ : (evalK3 v φ).isStrict ∨ (evalK3 v ψ).isStrict := by
        cases h1 : evalK3 v φ <;> cases h2 : evalK3 v ψ <;>
          simp [evalK3, h1, h2, k3Or, K3.isStrict] at hAB ⊢
      rcases hφψ with hφ | hψ
      · refine ih1 v (fun γ hγ => ?_)
        simp only [List.mem_cons] at hγ
        rcases hγ with rfl | hγ
        · exact hφ
        · exact hall γ (List.mem_cons_of_mem _ hγ)
      · refine ih2 v (fun γ hγ => ?_)
        simp only [List.mem_cons] at hγ
        rcases hγ with rfl | hγ
        · exact hψ
        · exact hall γ (List.mem_cons_of_mem _ hγ)
  | @disjR φ ψ Γ Δ _ ih =>
      intro v hall
      obtain ⟨δ, hδ, hT⟩ := ih v hall
      simp only [List.mem_cons] at hδ
      rcases hδ with hEq1 | hEq2 | hδ
      · rw [hEq1] at hT
        refine ⟨.disj φ ψ, List.mem_cons_self, ?_⟩
        cases h1 : evalK3 v φ <;> cases h2 : evalK3 v ψ <;>
          simp [satST, evalK3, h1, h2, k3Or, K3.isTol] at hT ⊢
      · rw [hEq2] at hT
        refine ⟨.disj φ ψ, List.mem_cons_self, ?_⟩
        cases h1 : evalK3 v φ <;> cases h2 : evalK3 v ψ <;>
          simp [satST, evalK3, h1, h2, k3Or, K3.isTol] at hT ⊢
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hT⟩
  | @impL φ ψ Γ Δ _ _ ih1 ih2 =>
      intro v hall
      have hAB : (evalK3 v (.imp φ ψ)).isStrict := hall (.imp φ ψ) List.mem_cons_self
      have hΓ : ∀ γ ∈ Γ, satTS 0 v γ := fun γ hγ => hall γ (List.mem_cons_of_mem _ hγ)
      have hsplit : evalK3 v φ = .F ∨ (evalK3 v ψ).isStrict := by
        cases h1 : evalK3 v φ <;> cases h2 : evalK3 v ψ <;>
          simp [evalK3, h1, h2, k3Imp, k3Neg, k3Or, K3.isStrict] at hAB ⊢
      rcases hsplit with hφF | hψT
      · obtain ⟨δ, hδ, hT⟩ := ih1 v hΓ
        simp only [List.mem_cons] at hδ
        rcases hδ with rfl | hδ
        · simp [satST, hφF, K3.isTol] at hT
        · exact ⟨δ, hδ, hT⟩
      · refine ih2 v (fun γ hγ => ?_)
        simp only [List.mem_cons] at hγ
        rcases hγ with rfl | hγ
        · exact hψT
        · exact hΓ γ hγ
  | @impR φ ψ Γ Δ _ ih =>
      intro v hall
      cases h1 : evalK3 v φ
      · exact ⟨.imp φ ψ, List.mem_cons_self, by simp [satST, evalK3, h1, k3Imp, k3Neg, k3Or, K3.isTol]⟩
      · refine ⟨.imp φ ψ, List.mem_cons_self, ?_⟩
        cases h2 : evalK3 v ψ <;> simp [satST, evalK3, h1, h2, k3Imp, k3Neg, k3Or, K3.isTol]
      · have hall' : ∀ γ ∈ φ :: Γ, satTS 0 v γ := by
          intro γ hγ
          simp only [List.mem_cons] at hγ
          rcases hγ with rfl | hγ
          · simp [satTS, h1, K3.isStrict]
          · exact hall γ hγ
        obtain ⟨δ, hδ, hT⟩ := ih v hall'
        simp only [List.mem_cons] at hδ
        rcases hδ with hEq | hδ
        · rw [hEq] at hT
          refine ⟨.imp φ ψ, List.mem_cons_self, ?_⟩
          cases h2 : evalK3 v ψ <;>
            simp [satST, evalK3, h1, h2, k3Imp, k3Neg, k3Or, K3.isTol] at hT ⊢
        · exact ⟨δ, List.mem_cons_of_mem _ hδ, hT⟩
  | @tL c Γ Δ _ ih =>
      intro v hall
      refine ih v (fun γ hγ => ?_)
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | hγ
      · have hTc := hall (Form.T c) List.mem_cons_self
        simp only [satTS, evalK3_transparent] at hTc
        exact hTc
      · exact hall γ (List.mem_cons_of_mem _ hγ)
  | @tR c Γ Δ _ ih =>
      intro v hall
      obtain ⟨δ, hδ, hT⟩ := ih v hall
      simp only [List.mem_cons] at hδ
      rcases hδ with rfl | hδ
      · refine ⟨Form.T c, List.mem_cons_self, ?_⟩
        simp only [satST, evalK3_transparent]
        exact hT
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hT⟩

/-- Non-Explosion of `ST_T`: even with unrestricted Transparent Truth, Liar, and Curry,
    neither the empty sequent `⊢` nor `⊢ ⊥` is derivable! -/
theorem stDeriv_non_explosion : ¬ STDeriv [] [] ∧ ¬ STDeriv [] [.bot] := by
  constructor
  · intro h
    obtain ⟨_, hmem, _⟩ := stDeriv_sound h (fun _ => K3.F) (fun _ hm => nomatch hm)
    exact nomatch hmem
  · intro h
    obtain ⟨δ, hmem, hT⟩ := stDeriv_sound h (fun _ => K3.F) (fun _ hm => nomatch hm)
    simp at hmem; subst hmem
    simp [satST, evalK3, K3.isTol] at hT

-- Classical Completeness & Conservativity of `STDeriv` over `CL`

def Form.complexity : Form → Nat
  | .atom _   => 0
  | .bot      => 0
  | .tLiar    => 0
  | .tCurry   => 0
  | .neg φ    => φ.complexity + 1
  | .conj φ ψ => φ.complexity + ψ.complexity + 1
  | .disj φ ψ => φ.complexity + ψ.complexity + 1
  | .imp φ ψ  => φ.complexity + ψ.complexity + 1
  | .truth φ  => φ.complexity + 1

def listComplexity : List Form → Nat
  | []      => 0
  | φ :: xs => φ.complexity + listComplexity xs

theorem listComplexity_append (xs ys : List Form) :
    listComplexity (xs ++ ys) = listComplexity xs + listComplexity ys := by
  induction xs with
  | nil => simp [listComplexity]
  | cons a xs ih => simp [listComplexity, ih, Nat.add_assoc]

private theorem find_compound_or_atomic (L : List Form) :
    (∃ l₁ a l₂, L = l₁ ++ a :: l₂ ∧ a.complexity > 0) ∨
    (∀ x ∈ L, x.complexity = 0) := by
  induction L with
  | nil => exact Or.inr (fun _ h => nomatch h)
  | cons a xs ih =>
      by_cases ha : a.complexity > 0
      · exact Or.inl ⟨[], a, xs, rfl, ha⟩
      · rcases ih with ⟨l₁, b, l₂, rfl, hb⟩ | hall
        · exact Or.inl ⟨a :: l₁, b, l₂, rfl, hb⟩
        · refine Or.inr (fun x hx => ?_)
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hall x hx

/-- Full Classical Completeness of Cut-Free `ST_T`:
    Every classically valid `classicalSafe` (hence every T-free) sequent is derivable in `STDeriv`. -/
theorem stDeriv_classical_complete :
    ∀ (k : Nat) (Γ Δ : List Form),
      listComplexity Γ + listComplexity Δ ≤ k →
      (∀ γ ∈ Γ, γ.classicalSafe) →
      (∀ δ ∈ Δ, δ.classicalSafe) →
      validCL 1 (Γ, Δ) →
      STDeriv Γ Δ := by
  intro k
  induction k with
  | zero =>
      intro Γ Δ hle hΓ hΔ hcl
      have hΓ0 : ∀ γ ∈ Γ, γ.complexity = 0 := by
        rcases find_compound_or_atomic Γ with ⟨l₁, a, l₂, rfl, ha⟩ | hall
        · rw [listComplexity_append] at hle; simp [listComplexity] at hle; omega
        · exact hall
      have hΔ0 : ∀ δ ∈ Δ, δ.complexity = 0 := by
        rcases find_compound_or_atomic Δ with ⟨l₁, a, l₂, rfl, ha⟩ | hall
        · rw [listComplexity_append] at hle; simp [listComplexity] at hle; omega
        · exact hall
      by_cases hbot : Form.bot ∈ Γ
      · exact STDeriv.structR (fun _ h => False.elim (List.not_mem_nil h))
          (STDeriv.structL (fun x hx => by simp at hx; subst hx; exact hbot) STDeriv.botL)
      · by_cases hshared : ∃ φ, φ ∈ Γ ∧ φ ∈ Δ
        · obtain ⟨φ, hφΓ, hφΔ⟩ := hshared
          exact STDeriv.structR (fun x hx => by simp at hx; subst hx; exact hφΔ)
            (STDeriv.structL (fun x hx => by simp at hx; subst hx; exact hφΓ) (@STDeriv.id φ))
        · exfalso
          let v : Nat → Bool := fun n => decide (Form.atom n ∈ Γ)
          have hΓt : ∀ γ ∈ Γ, satCL 0 v γ := by
            intro γ hγ
            have hc := hΓ0 γ hγ
            have hs := hΓ γ hγ
            cases γ with
            | atom n => simp [satCL, evalCL, v, hγ]
            | bot => exact False.elim (hbot hγ)
            | neg _ => simp [Form.complexity] at hc
            | conj _ _ => simp [Form.complexity] at hc
            | disj _ _ => simp [Form.complexity] at hc
            | imp _ _ => simp [Form.complexity] at hc
            | truth _ => simp [Form.complexity] at hc
            | tLiar => exact False.elim hs
            | tCurry => exact False.elim hs
          obtain ⟨δ, hδ, hδt⟩ := hcl v hΓt
          have hc := hΔ0 δ hδ
          have hs := hΔ δ hδ
          cases δ with
          | atom n =>
              simp [satCL, evalCL, v] at hδt
              exact hshared ⟨.atom n, hδt, hδ⟩
          | bot => simp [satCL, evalCL] at hδt
          | neg _ => simp [Form.complexity] at hc
          | conj _ _ => simp [Form.complexity] at hc
          | disj _ _ => simp [Form.complexity] at hc
          | imp _ _ => simp [Form.complexity] at hc
          | truth _ => simp [Form.complexity] at hc
          | tLiar => exact False.elim hs
          | tCurry => exact False.elim hs
  | succ k ih =>
      intro Γ Δ hle hΓ hΔ hcl
      rcases find_compound_or_atomic Γ with ⟨l₁, a, l₂, rfl, ha⟩ | hΓ0
      · have hrest_sub : ∀ x, x ∈ l₁ ++ l₂ → x ∈ l₁ ++ a :: l₂ := by
          intro x hx; simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have ha_mem : a ∈ l₁ ++ a :: l₂ := by simp
        have ha_safe : a.classicalSafe := hΓ a ha_mem
        have hΓ' : ∀ γ ∈ l₁ ++ l₂, γ.classicalSafe := fun γ hγ => hΓ γ (hrest_sub γ hγ)
        have hcomp : listComplexity (l₁ ++ l₂) + a.complexity + listComplexity Δ ≤ k + 1 := by
          rw [listComplexity_append] at hle ⊢
          simp only [listComplexity] at hle
          omega
        cases a with
        | atom _ => simp [Form.complexity] at ha
        | bot => simp [Form.complexity] at ha
        | tLiar => exact False.elim ha_safe
        | tCurry => exact False.elim ha_safe
        | neg φ =>
            have hstep : STDeriv (l₁ ++ l₂) (φ :: Δ) := ih (l₁ ++ l₂) (φ :: Δ)
              (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
              hΓ'
              (fun δ hδ => by
                simp only [List.mem_cons] at hδ
                rcases hδ with rfl | hδ
                · exact ha_safe
                · exact hΔ δ hδ)
              (fun v hall => by
                cases hφ : evalCL v φ
                · have hall' : ∀ γ ∈ l₁ ++ .neg φ :: l₂, satCL 0 v γ := by
                    intro γ hγ
                    simp only [List.mem_append, List.mem_cons] at hγ
                    rcases hγ with h1 | rfl | h2
                    · exact hall γ (List.mem_append_left l₂ h1)
                    · simp [satCL, evalCL, hφ]
                    · exact hall γ (List.mem_append_right l₁ h2)
                  obtain ⟨δ, hδ, hδt⟩ := hcl v hall'
                  exact ⟨δ, List.mem_cons_of_mem φ hδ, hδt⟩
                · exact ⟨φ, List.mem_cons_self, hφ⟩)
            exact STDeriv.structL (fun x hx => by
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ha_mem
              · exact hrest_sub x hx) (STDeriv.negL hstep)
        | conj φ ψ =>
            have hstep : STDeriv (φ :: ψ :: (l₁ ++ l₂)) Δ := ih (φ :: ψ :: (l₁ ++ l₂)) Δ
              (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
              (fun γ hγ => by
                simp only [List.mem_cons] at hγ
                rcases hγ with rfl | rfl | hγ
                · exact ha_safe.1
                · exact ha_safe.2
                · exact hΓ' γ hγ)
              hΔ
              (fun v hall => by
                have hφt : evalCL v φ = true := hall φ List.mem_cons_self
                have hψt : evalCL v ψ = true := hall ψ (List.mem_cons_of_mem _ List.mem_cons_self)
                refine hcl v (fun γ hγ => ?_)
                simp only [List.mem_append, List.mem_cons] at hγ
                rcases hγ with h1 | rfl | h2
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left l₂ h1)))
                · simp [satCL, evalCL, hφt, hψt]
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right l₁ h2))))
            exact STDeriv.structL (fun x hx => by
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ha_mem
              · exact hrest_sub x hx) (STDeriv.conjL hstep)
        | disj φ ψ =>
            have hstep1 : STDeriv (φ :: (l₁ ++ l₂)) Δ := ih (φ :: (l₁ ++ l₂)) Δ
              (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
              (fun γ hγ => by
                simp only [List.mem_cons] at hγ
                rcases hγ with rfl | hγ
                · exact ha_safe.1
                · exact hΓ' γ hγ)
              hΔ
              (fun v hall => by
                have hφt : evalCL v φ = true := hall φ List.mem_cons_self
                refine hcl v (fun γ hγ => ?_)
                simp only [List.mem_append, List.mem_cons] at hγ
                rcases hγ with h1 | rfl | h2
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_append_left l₂ h1))
                · simp [satCL, evalCL, hφt]
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_append_right l₁ h2)))
            have hstep2 : STDeriv (ψ :: (l₁ ++ l₂)) Δ := ih (ψ :: (l₁ ++ l₂)) Δ
              (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
              (fun γ hγ => by
                simp only [List.mem_cons] at hγ
                rcases hγ with rfl | hγ
                · exact ha_safe.2
                · exact hΓ' γ hγ)
              hΔ
              (fun v hall => by
                have hψt : evalCL v ψ = true := hall ψ List.mem_cons_self
                refine hcl v (fun γ hγ => ?_)
                simp only [List.mem_append, List.mem_cons] at hγ
                rcases hγ with h1 | rfl | h2
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_append_left l₂ h1))
                · simp [satCL, evalCL, hψt]
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_append_right l₁ h2)))
            exact STDeriv.structL (fun x hx => by
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ha_mem
              · exact hrest_sub x hx) (STDeriv.disjL hstep1 hstep2)
        | imp φ ψ =>
            have hstep1 : STDeriv (l₁ ++ l₂) (φ :: Δ) := ih (l₁ ++ l₂) (φ :: Δ)
              (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
              hΓ'
              (fun δ hδ => by
                simp only [List.mem_cons] at hδ
                rcases hδ with rfl | hδ
                · exact ha_safe.1
                · exact hΔ δ hδ)
              (fun v hall => by
                cases hφ : evalCL v φ
                · have hall' : ∀ γ ∈ l₁ ++ .imp φ ψ :: l₂, satCL 0 v γ := by
                    intro γ hγ
                    simp only [List.mem_append, List.mem_cons] at hγ
                    rcases hγ with h1 | rfl | h2
                    · exact hall γ (List.mem_append_left l₂ h1)
                    · simp [satCL, evalCL, hφ]
                    · exact hall γ (List.mem_append_right l₁ h2)
                  obtain ⟨δ, hδ, hδt⟩ := hcl v hall'
                  exact ⟨δ, List.mem_cons_of_mem φ hδ, hδt⟩
                · exact ⟨φ, List.mem_cons_self, hφ⟩)
            have hstep2 : STDeriv (ψ :: (l₁ ++ l₂)) Δ := ih (ψ :: (l₁ ++ l₂)) Δ
              (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
              (fun γ hγ => by
                simp only [List.mem_cons] at hγ
                rcases hγ with rfl | hγ
                · exact ha_safe.2
                · exact hΓ' γ hγ)
              hΔ
              (fun v hall => by
                have hψt : evalCL v ψ = true := hall ψ List.mem_cons_self
                refine hcl v (fun γ hγ => ?_)
                simp only [List.mem_append, List.mem_cons] at hγ
                rcases hγ with h1 | rfl | h2
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_append_left l₂ h1))
                · simp [satCL, evalCL, hψt]
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_append_right l₁ h2)))
            exact STDeriv.structL (fun x hx => by
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ha_mem
              · exact hrest_sub x hx) (STDeriv.impL hstep1 hstep2)
        | truth φ =>
            have hstep : STDeriv (φ :: (l₁ ++ l₂)) Δ := ih (φ :: (l₁ ++ l₂)) Δ
              (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
              (fun γ hγ => by
                simp only [List.mem_cons] at hγ
                rcases hγ with rfl | hγ
                · exact ha_safe
                · exact hΓ' γ hγ)
              hΔ
              (fun v hall => by
                have hφt : evalCL v φ = true := hall φ List.mem_cons_self
                refine hcl v (fun γ hγ => ?_)
                simp only [List.mem_append, List.mem_cons] at hγ
                rcases hγ with h1 | rfl | h2
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_append_left l₂ h1))
                · exact hφt
                · exact hall γ (List.mem_cons_of_mem _ (List.mem_append_right l₁ h2)))
            exact STDeriv.structL (fun x hx => by
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ha_mem
              · exact hrest_sub x hx) (@STDeriv.tL (.quote φ) (l₁ ++ l₂) Δ hstep)
      · rcases find_compound_or_atomic Δ with ⟨l₁, a, l₂, rfl, ha⟩ | hΔ0
        · have hrest_sub : ∀ x, x ∈ l₁ ++ l₂ → x ∈ l₁ ++ a :: l₂ := by
            intro x hx; simp only [List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          have ha_mem : a ∈ l₁ ++ a :: l₂ := by simp
          have ha_safe : a.classicalSafe := hΔ a ha_mem
          have hΔ' : ∀ δ ∈ l₁ ++ l₂, δ.classicalSafe := fun δ hδ => hΔ δ (hrest_sub δ hδ)
          have hcomp : listComplexity Γ + (listComplexity (l₁ ++ l₂) + a.complexity) ≤ k + 1 := by
            rw [listComplexity_append] at hle ⊢
            simp only [listComplexity] at hle
            omega
          cases a with
          | atom _ => simp [Form.complexity] at ha
          | bot => simp [Form.complexity] at ha
          | tLiar => exact False.elim ha_safe
          | tCurry => exact False.elim ha_safe
          | neg φ =>
              have hstep : STDeriv (φ :: Γ) (l₁ ++ l₂) := ih (φ :: Γ) (l₁ ++ l₂)
                (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
                (fun γ hγ => by
                  simp only [List.mem_cons] at hγ
                  rcases hγ with rfl | hγ
                  · exact ha_safe
                  · exact hΓ γ hγ)
                hΔ'
                (fun v hall => by
                  have hφt : evalCL v φ = true := hall φ List.mem_cons_self
                  obtain ⟨δ, hδ, hδt⟩ := hcl v (fun γ hγ => hall γ (List.mem_cons_of_mem φ hγ))
                  simp only [List.mem_append, List.mem_cons] at hδ
                  rcases hδ with h1 | rfl | h2
                  · exact ⟨δ, List.mem_append_left l₂ h1, hδt⟩
                  · simp [satCL, evalCL, hφt] at hδt
                  · exact ⟨δ, List.mem_append_right l₁ h2, hδt⟩)
              exact STDeriv.structR (fun x hx => by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ha_mem
                · exact hrest_sub x hx) (STDeriv.negR hstep)
          | conj φ ψ =>
              have hstep1 : STDeriv Γ (φ :: (l₁ ++ l₂)) := ih Γ (φ :: (l₁ ++ l₂))
                (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
                hΓ
                (fun δ hδ => by
                  simp only [List.mem_cons] at hδ
                  rcases hδ with rfl | hδ
                  · exact ha_safe.1
                  · exact hΔ' δ hδ)
                (fun v hall => by
                  obtain ⟨δ, hδ, hδt⟩ := hcl v hall
                  simp only [List.mem_append, List.mem_cons] at hδ
                  rcases hδ with h1 | rfl | h2
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_append_left l₂ h1), hδt⟩
                  · simp only [satCL, evalCL, Bool.and_eq_true] at hδt
                    exact ⟨φ, List.mem_cons_self, hδt.1⟩
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_append_right l₁ h2), hδt⟩)
              have hstep2 : STDeriv Γ (ψ :: (l₁ ++ l₂)) := ih Γ (ψ :: (l₁ ++ l₂))
                (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
                hΓ
                (fun δ hδ => by
                  simp only [List.mem_cons] at hδ
                  rcases hδ with rfl | hδ
                  · exact ha_safe.2
                  · exact hΔ' δ hδ)
                (fun v hall => by
                  obtain ⟨δ, hδ, hδt⟩ := hcl v hall
                  simp only [List.mem_append, List.mem_cons] at hδ
                  rcases hδ with h1 | rfl | h2
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_append_left l₂ h1), hδt⟩
                  · simp only [satCL, evalCL, Bool.and_eq_true] at hδt
                    exact ⟨ψ, List.mem_cons_self, hδt.2⟩
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_append_right l₁ h2), hδt⟩)
              exact STDeriv.structR (fun x hx => by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ha_mem
                · exact hrest_sub x hx) (STDeriv.conjR hstep1 hstep2)
          | disj φ ψ =>
              have hstep : STDeriv Γ (φ :: ψ :: (l₁ ++ l₂)) := ih Γ (φ :: ψ :: (l₁ ++ l₂))
                (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
                hΓ
                (fun δ hδ => by
                  simp only [List.mem_cons] at hδ
                  rcases hδ with rfl | rfl | hδ
                  · exact ha_safe.1
                  · exact ha_safe.2
                  · exact hΔ' δ hδ)
                (fun v hall => by
                  obtain ⟨δ, hδ, hδt⟩ := hcl v hall
                  simp only [List.mem_append, List.mem_cons] at hδ
                  rcases hδ with h1 | rfl | h2
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left l₂ h1)), hδt⟩
                  · simp only [satCL, evalCL, Bool.or_eq_true] at hδt
                    rcases hδt with h1 | h2
                    · exact ⟨φ, List.mem_cons_self, h1⟩
                    · exact ⟨ψ, List.mem_cons_of_mem _ List.mem_cons_self, h2⟩
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right l₁ h2)), hδt⟩)
              exact STDeriv.structR (fun x hx => by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ha_mem
                · exact hrest_sub x hx) (STDeriv.disjR hstep)
          | imp φ ψ =>
              have hstep : STDeriv (φ :: Γ) (ψ :: (l₁ ++ l₂)) := ih (φ :: Γ) (ψ :: (l₁ ++ l₂))
                (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
                (fun γ hγ => by
                  simp only [List.mem_cons] at hγ
                  rcases hγ with rfl | hγ
                  · exact ha_safe.1
                  · exact hΓ γ hγ)
                (fun δ hδ => by
                  simp only [List.mem_cons] at hδ
                  rcases hδ with rfl | hδ
                  · exact ha_safe.2
                  · exact hΔ' δ hδ)
                (fun v hall => by
                  have hφt : evalCL v φ = true := hall φ List.mem_cons_self
                  obtain ⟨δ, hδ, hδt⟩ := hcl v (fun γ hγ => hall γ (List.mem_cons_of_mem φ hγ))
                  simp only [List.mem_append, List.mem_cons] at hδ
                  rcases hδ with h1 | rfl | h2
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_append_left l₂ h1), hδt⟩
                  · simp only [satCL, evalCL, hφt, Bool.not_true, Bool.false_or] at hδt
                    exact ⟨ψ, List.mem_cons_self, hδt⟩
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_append_right l₁ h2), hδt⟩)
              exact STDeriv.structR (fun x hx => by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ha_mem
                · exact hrest_sub x hx) (STDeriv.impR hstep)
          | truth φ =>
              have hstep : STDeriv Γ (φ :: (l₁ ++ l₂)) := ih Γ (φ :: (l₁ ++ l₂))
                (by simp only [Form.complexity, listComplexity] at hcomp ⊢; omega)
                hΓ
                (fun δ hδ => by
                  simp only [List.mem_cons] at hδ
                  rcases hδ with rfl | hδ
                  · exact ha_safe
                  · exact hΔ' δ hδ)
                (fun v hall => by
                  obtain ⟨δ, hδ, hδt⟩ := hcl v hall
                  simp only [List.mem_append, List.mem_cons] at hδ
                  rcases hδ with h1 | rfl | h2
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_append_left l₂ h1), hδt⟩
                  · exact ⟨φ, List.mem_cons_self, hδt⟩
                  · exact ⟨δ, List.mem_cons_of_mem _ (List.mem_append_right l₁ h2), hδt⟩)
              exact STDeriv.structR (fun x hx => by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact ha_mem
                · exact hrest_sub x hx) (@STDeriv.tR (.quote φ) Γ (l₁ ++ l₂) hstep)
        · have hcomp0 : listComplexity Γ + listComplexity Δ = 0 := by
            have aux : ∀ L : List Form, (∀ x ∈ L, x.complexity = 0) → listComplexity L = 0 := by
              intro L hL
              induction L with
              | nil => rfl
              | cons x xs ihL =>
                  simp [listComplexity, hL x List.mem_cons_self,
                    ihL (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
            rw [aux Γ hΓ0, aux Δ hΔ0]
          exact ih Γ Δ (by omega) hΓ hΔ hcl

/-- Ripley (2012) Classical Conservativity Theorem:
    On the `T`-free (in fact all `classicalSafe`) fragment, `ST_T` derives EXACTLY the
    classically valid sequents — neither missing any tautology nor adding any non-classical theorem! -/
theorem stDeriv_conservative_over_CL (Γ Δ : List Form)
    (hΓ : ∀ γ ∈ Γ, γ.tFree) (hΔ : ∀ δ ∈ Δ, δ.tFree) :
    STDeriv Γ Δ ↔ validCL 1 (Γ, Δ) := by
  have hΓs : ∀ γ ∈ Γ, γ.classicalSafe := fun γ hγ => Form.tFree_imp_classicalSafe (hΓ γ hγ)
  have hΔs : ∀ δ ∈ Δ, δ.classicalSafe := fun δ hδ => Form.tFree_imp_classicalSafe (hΔ δ hδ)
  constructor
  · intro hd
    exact (st_cl_coincidence_all_levels 1 (Γ, Δ) ⟨hΓs, hΔs⟩).mp (stDeriv_sound hd)
  · intro hcl
    exact stDeriv_classical_complete (listComplexity Γ + listComplexity Δ) Γ Δ (Nat.le_refl _) hΓs hΔs hcl

-- Explicit Anti-Vacuity Witnesses in Cut-Free `STDeriv`

theorem stDeriv_lem_witness : STDeriv [] [.disj (.atom 0) (.neg (.atom 0))] :=
  STDeriv.disjR (STDeriv.structR
    (fun x hx => by
      simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h))
    (STDeriv.negR STDeriv.id))

theorem stDeriv_truth_lem_witness :
    STDeriv [] [.T (.quote (.disj (.atom 0) (.neg (.atom 0))))] :=
  @STDeriv.tR (.quote (.disj (.atom 0) (.neg (.atom 0)))) [] [] stDeriv_lem_witness

theorem stDeriv_liar_pos : STDeriv [] [.T .liar] :=
  STDeriv.cR (@STDeriv.tR .liar [] [.T .liar] (STDeriv.negR (@STDeriv.id (.T .liar))))

theorem stDeriv_liar_neg : STDeriv [.T .liar] [] :=
  STDeriv.cL (@STDeriv.tL .liar [.T .liar] [] (STDeriv.negL (@STDeriv.id (.T .liar))))

theorem stDeriv_liar_self_neg : STDeriv [.T .liar] [.neg (.T .liar)] :=
  STDeriv.wR stDeriv_liar_neg

theorem stDeriv_curry_neg : STDeriv [.T .curry] [] :=
  STDeriv.cL (@STDeriv.tL .curry [.T .curry] []
    (STDeriv.impL (@STDeriv.id (.T .curry))
      (STDeriv.structL (fun x hx => by simp at hx; subst hx; exact List.mem_cons_self) STDeriv.botL)))

theorem stDeriv_curry_pos : STDeriv [] [.T .curry] :=
  @STDeriv.tR .curry [] [] (STDeriv.impR (STDeriv.wR stDeriv_curry_neg))

-- Sharp Collapse Theorems: Adding Unrestricted Cut to `ST_T` Explodes via Liar OR Curry!

/-- Sharp Collapse (a): `ST_T + Cut` derives `⊢` and `⊢ ⊥` via the Transparent Liar. -/
theorem stDerivCut_liar_explosion : STDerivCut [] [] ∧ STDerivCut [] [.bot] :=
  ⟨STDerivCut.cut (STDerivCut.ofST stDeriv_liar_pos) (STDerivCut.ofST stDeriv_liar_neg),
   STDerivCut.cut
     (STDerivCut.ofST (STDeriv.structR (fun x hx => by simp at hx; subst hx; exact List.mem_cons_self) stDeriv_liar_pos))
     (STDerivCut.ofST (STDeriv.wR stDeriv_liar_neg))⟩

/-- Sharp Collapse (b): `ST_T + Cut` derives `⊢` and `⊢ ⊥` via Negation-Free Transparent Curry. -/
theorem stDerivCut_curry_explosion : STDerivCut [] [] ∧ STDerivCut [] [.bot] :=
  ⟨STDerivCut.cut (STDerivCut.ofST stDeriv_curry_pos) (STDerivCut.ofST stDeriv_curry_neg),
   STDerivCut.cut
     (STDerivCut.ofST (STDeriv.structR (fun x hx => by simp at hx; subst hx; exact List.mem_cons_self) stDeriv_curry_pos))
     (STDerivCut.ofST (STDeriv.wR stDeriv_curry_neg))⟩

-- ============================================================================
-- SECTION 5: Pillar B2 — Contraction-Free Transparent Truth WITH Cut (`CFDeriv`)
-- ============================================================================

/-- Exact multiset permutation (preserves multiplicity — NO contraction!). -/
inductive BagPerm {α : Type} : List α → List α → Prop where
  | refl  (l : List α) : BagPerm l l
  | cons  (x : α) {l₁ l₂} : BagPerm l₁ l₂ → BagPerm (x :: l₁) (x :: l₂)
  | swap  (x y : α) (l : List α) : BagPerm (x :: y :: l) (y :: x :: l)
  | trans {l₁ l₂ l₃} : BagPerm l₁ l₂ → BagPerm l₂ l₃ → BagPerm l₁ l₃

def sumMap {α : Type} (f : α → Nat) : List α → Nat
  | []      => 0
  | x :: xs => f x + sumMap f xs

theorem sumMap_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumMap f (xs ++ ys) = sumMap f xs + sumMap f ys := by
  induction xs with
  | nil => simp [sumMap]
  | cons a xs ih => simp [sumMap, ih, Nat.add_assoc]

theorem sumMap_perm {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : BagPerm l₁ l₂) :
    sumMap f l₁ = sumMap f l₂ := by
  induction h with
  | refl _ => rfl
  | cons x _ ih => simp [sumMap, ih]
  | swap x y l => simp [sumMap]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-- Exact integer Lukasiewicz MV potential `S(Γ ⊢ Δ) = ∑ (2 - v(γ)) + ∑ v(δ)` (grid `M = 2`). -/
def l3Potential (v : Nat → Nat) (Γ Δ : List Form) : Nat :=
  sumMap (fun g => 2 - evalL3 v g) Γ + sumMap (evalL3 v) Δ

/-- Contraction-Free Multiplicative Transparent Truth Sequent Calculus WITH UNRESTRICTED CUT
    (`CF_T`, Zardini 2011 / Multiplicative Affine Logic + Transparent Truth). -/
inductive CFDeriv : List Form → List Form → Prop where
  | id    {φ} : CFDeriv [φ] [φ]
  | botL      : CFDeriv [.bot] []
  | wL    {φ Γ Δ} : CFDeriv Γ Δ → CFDeriv (φ :: Γ) Δ
  | wR    {φ Γ Δ} : CFDeriv Γ Δ → CFDeriv Γ (φ :: Δ)
  | exL   {Γ₁ Γ₂ Δ} : BagPerm Γ₁ Γ₂ → CFDeriv Γ₁ Δ → CFDeriv Γ₂ Δ
  | exR   {Γ Δ₁ Δ₂} : BagPerm Δ₁ Δ₂ → CFDeriv Γ Δ₁ → CFDeriv Γ Δ₂
  | cut   {φ Γ₁ Γ₂ Δ₁ Δ₂} : CFDeriv Γ₁ (φ :: Δ₁) → CFDeriv (φ :: Γ₂) Δ₂ → CFDeriv (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)
  | negL  {φ Γ Δ} : CFDeriv Γ (φ :: Δ) → CFDeriv (.neg φ :: Γ) Δ
  | negR  {φ Γ Δ} : CFDeriv (φ :: Γ) Δ → CFDeriv Γ (.neg φ :: Δ)
  | conjL {φ ψ Γ Δ} : CFDeriv (φ :: ψ :: Γ) Δ → CFDeriv (.conj φ ψ :: Γ) Δ
  | conjR {φ ψ Γ₁ Γ₂ Δ₁ Δ₂} : CFDeriv Γ₁ (φ :: Δ₁) → CFDeriv Γ₂ (ψ :: Δ₂) → CFDeriv (Γ₁ ++ Γ₂) (.conj φ ψ :: (Δ₁ ++ Δ₂))
  | disjL {φ ψ Γ₁ Γ₂ Δ₁ Δ₂} : CFDeriv (φ :: Γ₁) Δ₁ → CFDeriv (ψ :: Γ₂) Δ₂ → CFDeriv (.disj φ ψ :: (Γ₁ ++ Γ₂)) (Δ₁ ++ Δ₂)
  | disjR {φ ψ Γ Δ} : CFDeriv Γ (φ :: ψ :: Δ) → CFDeriv Γ (.disj φ ψ :: Δ)
  | impL  {φ ψ Γ₁ Γ₂ Δ₁ Δ₂} : CFDeriv Γ₁ (φ :: Δ₁) → CFDeriv (ψ :: Γ₂) Δ₂ → CFDeriv (.imp φ ψ :: (Γ₁ ++ Γ₂)) (Δ₁ ++ Δ₂)
  | impR  {φ ψ Γ Δ} : CFDeriv (φ :: Γ) (ψ :: Δ) → CFDeriv Γ (.imp φ ψ :: Δ)
  | tL    {c : Name} {Γ Δ} : CFDeriv (c.decode :: Γ) Δ → CFDeriv (Form.T c :: Γ) Δ
  | tR    {c : Name} {Γ Δ} : CFDeriv Γ (c.decode :: Δ) → CFDeriv Γ (Form.T c :: Δ)

/-- `CF_T + Contraction`: Adds Left/Right Contraction to `CFDeriv` (which already has Cut). -/
inductive CFDerivContr : List Form → List Form → Prop where
  | ofCF {Γ Δ} : CFDeriv Γ Δ → CFDerivContr Γ Δ
  | cut  {φ Γ₁ Γ₂ Δ₁ Δ₂} : CFDerivContr Γ₁ (φ :: Δ₁) → CFDerivContr (φ :: Γ₂) Δ₂ → CFDerivContr (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂)
  | wR   {φ Γ Δ} : CFDerivContr Γ Δ → CFDerivContr Γ (φ :: Δ)
  | impR {φ ψ Γ Δ} : CFDerivContr (φ :: Γ) (ψ :: Δ) → CFDerivContr Γ (.imp φ ψ :: Δ)
  | tR   {c : Name} {Γ Δ} : CFDerivContr Γ (c.decode :: Δ) → CFDerivContr Γ (Form.T c :: Δ)
  | cL   {φ Γ Δ} : CFDerivContr (φ :: φ :: Γ) Δ → CFDerivContr (φ :: Γ) Δ
  | cR   {φ Γ Δ} : CFDerivContr Γ (φ :: φ :: Δ) → CFDerivContr Γ (φ :: Δ)

/-- Soundness of Contraction-Free `CF_T` (WITH unrestricted Cut!) under the
    exact integer Lukasiewicz MV potential invariant `l3Potential v Γ Δ ≥ 2`. -/
theorem cfDeriv_sound {Γ Δ : List Form} (h : CFDeriv Γ Δ) :
    ∀ v : Nat → Nat, (∀ n, v n ≤ 2) → l3Potential v Γ Δ ≥ 2 := by
  induction h with
  | @id φ =>
      intro v hv
      have hle := evalL3_le_two hv φ
      simp [l3Potential, sumMap]; omega
  | botL =>
      intro v _
      simp [l3Potential, sumMap, evalL3]
  | wL _ ih =>
      intro v hv
      have := ih v hv
      simp [l3Potential, sumMap] at this ⊢; omega
  | wR _ ih =>
      intro v hv
      have := ih v hv
      simp [l3Potential, sumMap] at this ⊢; omega
  | exL hp _ ih =>
      intro v hv
      have := ih v hv
      unfold l3Potential at this ⊢
      rw [← sumMap_perm _ hp]
      exact this
  | exR hp _ ih =>
      intro v hv
      have := ih v hv
      unfold l3Potential at this ⊢
      rw [← sumMap_perm _ hp]
      exact this
  | @cut φ Γ₁ Γ₂ Δ₁ Δ₂ _ _ ih1 ih2 =>
      intro v hv
      have h1 := ih1 v hv
      have h2 := ih2 v hv
      have hφ := evalL3_le_two hv φ
      simp [l3Potential, sumMap, sumMap_append] at h1 h2 ⊢
      omega
  | @negL φ Γ Δ _ ih =>
      intro v hv
      have h1 := ih v hv
      have hφ := evalL3_le_two hv φ
      simp [l3Potential, sumMap, evalL3, l3Neg] at h1 ⊢
      omega
  | @negR φ Γ Δ _ ih =>
      intro v hv
      have h1 := ih v hv
      have hφ := evalL3_le_two hv φ
      simp [l3Potential, sumMap, evalL3, l3Neg] at h1 ⊢
      omega
  | @conjL φ ψ Γ Δ _ ih =>
      intro v hv
      have h1 := ih v hv
      have hφ := evalL3_le_two hv φ
      have hψ := evalL3_le_two hv ψ
      simp [l3Potential, sumMap, evalL3, l3StrongAnd] at h1 ⊢
      omega
  | @conjR φ ψ Γ₁ Γ₂ Δ₁ Δ₂ _ _ ih1 ih2 =>
      intro v hv
      have h1 := ih1 v hv
      have h2 := ih2 v hv
      have hφ := evalL3_le_two hv φ
      have hψ := evalL3_le_two hv ψ
      simp [l3Potential, sumMap, sumMap_append, evalL3, l3StrongAnd] at h1 h2 ⊢
      omega
  | @disjL φ ψ Γ₁ Γ₂ Δ₁ Δ₂ _ _ ih1 ih2 =>
      intro v hv
      have h1 := ih1 v hv
      have h2 := ih2 v hv
      have hφ := evalL3_le_two hv φ
      have hψ := evalL3_le_two hv ψ
      simp [l3Potential, sumMap, sumMap_append, evalL3, l3StrongOr] at h1 h2 ⊢
      omega
  | @disjR φ ψ Γ Δ _ ih =>
      intro v hv
      have h1 := ih v hv
      have hφ := evalL3_le_two hv φ
      have hψ := evalL3_le_two hv ψ
      simp [l3Potential, sumMap, evalL3, l3StrongOr] at h1 ⊢
      omega
  | @impL φ ψ Γ₁ Γ₂ Δ₁ Δ₂ _ _ ih1 ih2 =>
      intro v hv
      have h1 := ih1 v hv
      have h2 := ih2 v hv
      have hφ := evalL3_le_two hv φ
      have hψ := evalL3_le_two hv ψ
      simp [l3Potential, sumMap, sumMap_append, evalL3, l3Imp] at h1 h2 ⊢
      omega
  | @impR φ ψ Γ Δ _ ih =>
      intro v hv
      have h1 := ih v hv
      have hφ := evalL3_le_two hv φ
      have hψ := evalL3_le_two hv ψ
      simp [l3Potential, sumMap, evalL3, l3Imp] at h1 ⊢
      omega
  | @tL c Γ Δ _ ih =>
      intro v hv
      have h1 := ih v hv
      simp only [l3Potential, sumMap, evalL3_transparent] at h1 ⊢
      exact h1
  | @tR c Γ Δ _ ih =>
      intro v hv
      have h1 := ih v hv
      simp only [l3Potential, sumMap, evalL3_transparent] at h1 ⊢
      exact h1

/-- Non-Explosion of `CF_T`: even WITH unrestricted Cut + Transparent Liar + Transparent Curry,
    neither `⊢` nor `⊢ ⊥` is derivable! -/
theorem cfDeriv_non_explosion : ¬ CFDeriv [] [] ∧ ¬ CFDeriv [] [.bot] := by
  constructor
  · intro h
    have hpot := cfDeriv_sound h (fun _ => 0) (fun _ => by omega)
    simp [l3Potential, sumMap] at hpot
  · intro h
    have hpot := cfDeriv_sound h (fun _ => 0) (fun _ => by omega)
    simp [l3Potential, sumMap, evalL3] at hpot

/-- Exact Resource-Multiplicity Boundary in `CF_T`:
    Double-copy `L, L ⊢`, `⊢ L, L`, and `K, K ⊢` ARE derivable,
    while single-copy `L ⊢`, `⊢ L`, and `K ⊢` are UNPROVABLE (blocking Cut to `⊢`)! -/
theorem cfDeriv_multiplicity_boundary :
    CFDeriv [.T .liar, .T .liar] [] ∧
    CFDeriv [] [.T .liar, .T .liar] ∧
    CFDeriv [.T .curry, .T .curry] [] ∧
    ¬ CFDeriv [.T .liar] [] ∧
    ¬ CFDeriv [] [.T .liar] ∧
    ¬ CFDeriv [.T .curry] [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact @CFDeriv.tL .liar [.T .liar] [] (CFDeriv.negL (@CFDeriv.id (.T .liar)))
  · exact @CFDeriv.tR .liar [] [.T .liar] (CFDeriv.negR (@CFDeriv.id (.T .liar)))
  · exact @CFDeriv.tL .curry [.T .curry] []
      (@CFDeriv.impL (.T .curry) .bot [.T .curry] [] [] [] (@CFDeriv.id (.T .curry)) CFDeriv.botL)
  · intro h
    have hpot := cfDeriv_sound h (fun _ => 0) (fun _ => by omega)
    simp [l3Potential, sumMap, Form.T, evalL3] at hpot
  · intro h
    have hpot := cfDeriv_sound h (fun _ => 0) (fun _ => by omega)
    simp [l3Potential, sumMap, Form.T, evalL3] at hpot
  · intro h
    have hpot := cfDeriv_sound h (fun _ => 0) (fun _ => by omega)
    simp [l3Potential, sumMap, Form.T, evalL3] at hpot

-- Explicit Anti-Vacuity Witnesses in Contraction-Free `CF_T` (WITH Cut!)

theorem cfDeriv_lem_witness : CFDeriv [] [.disj (.atom 0) (.neg (.atom 0))] :=
  CFDeriv.disjR (CFDeriv.exR (BagPerm.swap _ _ _) (CFDeriv.negR CFDeriv.id))

theorem cfDeriv_truth_lem_witness :
    CFDeriv [] [.T (.quote (.disj (.atom 0) (.neg (.atom 0))))] :=
  @CFDeriv.tR (.quote (.disj (.atom 0) (.neg (.atom 0)))) [] [] cfDeriv_lem_witness

theorem cfDeriv_modus_ponens_witness :
    CFDeriv [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] :=
  CFDeriv.exL (BagPerm.swap _ _ _)
    (@CFDeriv.impL (.atom 0) (.atom 1) [.atom 0] [] [] [.atom 1] CFDeriv.id CFDeriv.id)

theorem cfDeriv_cut_transitivity_witness {A B C : Form}
    (h1 : CFDeriv [A] [B]) (h2 : CFDeriv [B] [C]) : CFDeriv [A] [C] :=
  @CFDeriv.cut B [A] [] [] [C] h1 h2

-- Sharp Collapse Theorems: Adding Contraction to `CF_T` Explodes via Curry (Negation-Free!) OR Liar!

/-- Sharp Collapse (c): `CF_T + Contraction` derives `⊢` and `⊢ ⊥` via NEGATION-FREE Transparent Curry! -/
theorem cfDerivContr_curry_explosion : CFDerivContr [] [] ∧ CFDerivContr [] [.bot] := by
  have hk2 : CFDerivContr [.T .curry, .T .curry] [] :=
    CFDerivContr.ofCF cfDeriv_multiplicity_boundary.2.2.1
  have hk1 : CFDerivContr [.T .curry] [] := CFDerivContr.cL hk2
  have hkpos : CFDerivContr [] [.T .curry] :=
    @CFDerivContr.tR .curry [] [] (CFDerivContr.impR (CFDerivContr.wR hk1))
  have hempty : CFDerivContr [] [] := @CFDerivContr.cut (.T .curry) [] [] [] [] hkpos hk1
  exact ⟨hempty, CFDerivContr.wR hempty⟩

/-- Sharp Collapse (d): `CF_T + Contraction` derives `⊢` and `⊢ ⊥` via Transparent Liar! -/
theorem cfDerivContr_liar_explosion : CFDerivContr [] [] ∧ CFDerivContr [] [.bot] := by
  have hlpos : CFDerivContr [] [.T .liar] :=
    CFDerivContr.cR (CFDerivContr.ofCF cfDeriv_multiplicity_boundary.2.1)
  have hlneg : CFDerivContr [.T .liar] [] :=
    CFDerivContr.cL (CFDerivContr.ofCF cfDeriv_multiplicity_boundary.1)
  have hempty : CFDerivContr [] [] := @CFDerivContr.cut (.T .liar) [] [] [] [] hlpos hlneg
  exact ⟨hempty, CFDerivContr.wR hempty⟩

end SubstructuralTruth

-- ============================================================================
-- SECTION 6: Axiom Hygiene Audit (`#print axioms` on EVERY Main Theorem)
-- ============================================================================

#print axioms SubstructuralTruth.evalK3_transparent
#print axioms SubstructuralTruth.evalL3_transparent
#print axioms SubstructuralTruth.st_cl_coincidence_all_levels
#print axioms SubstructuralTruth.ts1_empty_pure
#print axioms SubstructuralTruth.st_hierarchy_strict_separation_all_n
#print axioms SubstructuralTruth.st_metacut_separation_all_n
#print axioms SubstructuralTruth.global_liar_hierarchy_separation_all_n
#print axioms SubstructuralTruth.control_k3_fails_lem
#print axioms SubstructuralTruth.control_lp_fails_efq
#print axioms SubstructuralTruth.control_lp_fails_mat_mp
#print axioms SubstructuralTruth.control_ts1_fails_id
#print axioms SubstructuralTruth.control_st1_validates_lem
#print axioms SubstructuralTruth.control_st1_validates_efq
#print axioms SubstructuralTruth.control_st1_validates_mat_mp
#print axioms SubstructuralTruth.sep_level2_cut_st1_vs_st2
#print axioms SubstructuralTruth.sep_level3_metacut_st2_vs_st3
#print axioms SubstructuralTruth.sep_level4_metametacut_st3_vs_st4
#print axioms SubstructuralTruth.level_collapsed_val_impossible
#print axioms SubstructuralTruth.stratified_val_consistent
#print axioms SubstructuralTruth.stDeriv_sound
#print axioms SubstructuralTruth.stDeriv_non_explosion
#print axioms SubstructuralTruth.stDeriv_classical_complete
#print axioms SubstructuralTruth.stDeriv_conservative_over_CL
#print axioms SubstructuralTruth.stDeriv_lem_witness
#print axioms SubstructuralTruth.stDeriv_truth_lem_witness
#print axioms SubstructuralTruth.stDeriv_liar_pos
#print axioms SubstructuralTruth.stDeriv_liar_neg
#print axioms SubstructuralTruth.stDeriv_liar_self_neg
#print axioms SubstructuralTruth.stDeriv_curry_pos
#print axioms SubstructuralTruth.stDeriv_curry_neg
#print axioms SubstructuralTruth.stDerivCut_liar_explosion
#print axioms SubstructuralTruth.stDerivCut_curry_explosion
#print axioms SubstructuralTruth.cfDeriv_sound
#print axioms SubstructuralTruth.cfDeriv_non_explosion
#print axioms SubstructuralTruth.cfDeriv_multiplicity_boundary
#print axioms SubstructuralTruth.cfDeriv_lem_witness
#print axioms SubstructuralTruth.cfDeriv_truth_lem_witness
#print axioms SubstructuralTruth.cfDeriv_modus_ponens_witness
#print axioms SubstructuralTruth.cfDeriv_cut_transitivity_witness
#print axioms SubstructuralTruth.cfDerivContr_curry_explosion
#print axioms SubstructuralTruth.cfDerivContr_liar_explosion
