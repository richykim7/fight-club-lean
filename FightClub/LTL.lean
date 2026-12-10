/-!
# A tiny linear temporal logic

Traces are infinite sequences `Nat → α`. A formula is a property of a trace,
read from its first position. Everything here is shallowly embedded: formulas
are Lean predicates, and the temporal operators are ordinary definitions.
-/

namespace LTL

/-- An infinite trace of observations. -/
abbrev Trace (α : Type) := Nat → α

/-- A linear-time property, evaluated at the start of a trace. -/
abbrev Formula (α : Type) := Trace α → Prop

variable {α : Type}

/-- The suffix of `σ` starting at position `n`. -/
abbrev Trace.drop (σ : Trace α) (n : Nat) : Trace α := fun k => σ (n + k)

/-- A property of the current observation. -/
abbrev atom (p : α → Prop) : Formula α := fun σ => p (σ 0)

/-- Lift a plain proposition to a (constant) formula. -/
abbrev lift (P : Prop) : Formula α := fun _ => P

abbrev lnot (φ : Formula α) : Formula α := fun σ => ¬ φ σ
abbrev land (φ ψ : Formula α) : Formula α := fun σ => φ σ ∧ ψ σ
abbrev lor  (φ ψ : Formula α) : Formula α := fun σ => φ σ ∨ ψ σ
abbrev limp (φ ψ : Formula α) : Formula α := fun σ => φ σ → ψ σ
abbrev liff (φ ψ : Formula α) : Formula α := fun σ => (φ σ ↔ ψ σ)
abbrev lall {β : Type} (φ : β → Formula α) : Formula α := fun σ => ∀ b, φ b σ

/-- ○φ : φ holds at the next position. -/
abbrev next (φ : Formula α) : Formula α := fun σ => φ (σ.drop 1)

/-- □φ : φ holds at every position from now on. -/
abbrev always (φ : Formula α) : Formula α := fun σ => ∀ n, φ (σ.drop n)

/-- ◇φ : φ holds at some position from now on. -/
abbrev eventually (φ : Formula α) : Formula α := fun σ => ∃ n, φ (σ.drop n)

/-- φ 𝓤 ψ : ψ eventually holds, and φ holds at every position before that. -/
abbrev «until» (φ ψ : Formula α) : Formula α :=
  fun σ => ∃ k, ψ (σ.drop k) ∧ ∀ j, j < k → φ (σ.drop j)

/-- φ 𝓦 ψ : weak until; φ holds until ψ, or φ holds forever. -/
abbrev wuntil (φ ψ : Formula α) : Formula α := fun σ => always φ σ ∨ «until» φ ψ σ

prefix:max "□" => always
prefix:max "◇" => eventually
prefix:max "○" => next
prefix:max "∼" => lnot
infixr:35 " ⋀ " => land
infixr:30 " ⋁ " => lor
infixr:25 " ⟹ " => limp
infix:20 " ⟺ " => liff
infix:40 " 𝓤 " => «until»
infix:40 " 𝓦 " => wuntil
notation "∀ₗ " x ", " φ => lall (fun x => φ)

/-! ## Basic facts -/

@[simp] theorem drop_drop (σ : Trace α) (m n : Nat) :
    (σ.drop m).drop n = σ.drop (m + n) := by
  funext k; simp [Trace.drop, Nat.add_assoc]

@[simp] theorem drop_zero (σ : Trace α) : σ.drop 0 = σ := by
  funext k; simp [Trace.drop]

theorem always_and (φ ψ : Formula α) (σ : Trace α) :
    □(φ ⋀ ψ) σ ↔ □φ σ ∧ □ψ σ :=
  ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩,
   fun h n => ⟨h.1 n, h.2 n⟩⟩

theorem always_mp {φ ψ : Formula α} {σ : Trace α} :
    □(φ ⟹ ψ) σ → □φ σ → □ψ σ :=
  fun h hφ n => h n (hφ n)

theorem always_now {φ : Formula α} {σ : Trace α} : □φ σ → φ σ := by
  intro h; simpa using h 0

theorem eventually_mono {φ ψ : Formula α} {σ : Trace α} :
    □(φ ⟹ ψ) σ → ◇φ σ → ◇ψ σ :=
  fun h ⟨n, hn⟩ => ⟨n, h n hn⟩

theorem until_eventually {φ ψ : Formula α} {σ : Trace α} : (φ 𝓤 ψ) σ → ◇ψ σ :=
  fun ⟨k, hk, _⟩ => ⟨k, hk⟩

/-- Duality: "not always" is "eventually not". -/
theorem not_always (φ : Formula α) (σ : Trace α) : ¬ □φ σ ↔ ◇(∼φ) σ := by
  simp [Classical.not_forall]

end LTL
