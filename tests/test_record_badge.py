from datetime import date

from certbounds.site.left_to_certify import NEW_RECORD_WINDOW_DAYS, record_badge_active


def test_window_is_183_days():
    assert NEW_RECORD_WINDOW_DAYS == 183


def test_badge_uses_original_discovery_date_not_certification_date():
    today = date(2026, 12, 3)
    # Discovered recently: badge shown.
    assert record_badge_active("2026-11-01", as_of=today)
    # Boundary: 182 days old still shown, 183 days old expired.
    assert record_badge_active("2026-06-04", as_of=today)
    assert not record_badge_active("2026-06-03", as_of=today)
    # Old original result re-certified today: no badge.
    assert not record_badge_active("2020-01-15", as_of=today)


def test_missing_or_invalid_discovery_date_never_badges():
    assert not record_badge_active(None)
    assert not record_badge_active("")
    assert not record_badge_active("not-a-date")


def test_future_discovery_date_never_badges():
    assert not record_badge_active("2027-01-01", as_of=date(2026, 12, 3))


def test_re_certification_only_never_badges():
    assert not record_badge_active("2026-12-01", as_of=date(2026, 12, 3),
                                   novelty_status="re_certification_only")
