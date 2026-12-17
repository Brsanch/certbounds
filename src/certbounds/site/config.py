"""Site-level configuration for CertBounds static output and discoverability metadata.

DEFAULT_SITE_BASE_URL is the public GitHub Pages URL of the project site (free hosting;
no custom domain). Pass --base-url to ``certify site`` to build for a different host.
"""

from __future__ import annotations

from dataclasses import dataclass
from urllib.parse import urlsplit

# Public base URL (GitHub Pages project site).
DEFAULT_SITE_BASE_URL = "https://brsanch.github.io/certbounds/"
DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER = False

DEFAULT_SITE_NAME = "CertBounds"
DEFAULT_DATA_LICENSE_URL = "https://creativecommons.org/licenses/by/4.0/"
DEFAULT_DATA_LICENSE_SPDX = "CC-BY-4.0"
DEFAULT_CODE_LICENSE_SPDX = "MIT"
DEFAULT_REPO_URL = "https://github.com/Brsanch/certbounds"
DEFAULT_CREATOR_NAME = "Bryan Sanchez"
DEFAULT_CREATOR_ORCID = "https://orcid.org/0009-0000-6080-5407"

DEFAULT_OG_IMAGE_RELPATH = "assets/og-card.png"
DEFAULT_OG_IMAGE_ALT = (
    "CertBounds — machine-checked [[n, k, d]]_q quantum error-correcting code bounds"
)
DEFAULT_OG_IMAGE_WIDTH = 1200
DEFAULT_OG_IMAGE_HEIGHT = 630

SITE_KEYWORDS: tuple[str, ...] = (
    "quantum error-correcting codes",
    "quantum codes",
    "stabilizer codes",
    "additive stabilizer codes",
    "quantum MDS codes",
    "qudit",
    "qubit",
    "qutrit",
    "ququart",
    "ququint",
    "minimum distance bounds",
    "Lean",
    "SAT/LRAT",
    "LP Farkas duals",
)


def normalize_base_url(url: str) -> str:
    """Validate and normalize a public HTTP(S) base URL to always end with a single '/'."""
    stripped = url.strip()
    if any(ch.isspace() for ch in stripped):
        raise ValueError(f"Site base_url must not contain embedded whitespace, got {url!r}")
    parsed = urlsplit(stripped)
    if parsed.scheme not in {"http", "https"} or not parsed.netloc:
        raise ValueError(
            f"Site base_url must be an absolute http:// or https:// URL with host, got {url!r}"
        )
    if parsed.query or parsed.fragment:
        raise ValueError(
            f"Site base_url must not contain query parameters or fragments, got {url!r}"
        )
    clean_path = parsed.path.rstrip("/")
    while "//" in clean_path:
        clean_path = clean_path.replace("//", "/")
    return f"{parsed.scheme}://{parsed.netloc}{clean_path}/"


def is_placeholder_url(url: str) -> bool:
    """Return True iff the default base URL is still marked placeholder and url matches it."""
    return DEFAULT_SITE_BASE_URL_IS_PLACEHOLDER and (
        normalize_base_url(url) == normalize_base_url(DEFAULT_SITE_BASE_URL)
    )


@dataclass(frozen=True)
class SiteConfig:
    """Immutable configuration controlling absolute URLs and metadata emitted by build_site()."""

    base_url: str = DEFAULT_SITE_BASE_URL
    is_placeholder_base_url: bool | None = None
    site_name: str = DEFAULT_SITE_NAME
    data_license_url: str = DEFAULT_DATA_LICENSE_URL
    repo_url: str = DEFAULT_REPO_URL
    creator_name: str = DEFAULT_CREATOR_NAME
    creator_orcid: str = DEFAULT_CREATOR_ORCID
    og_image_relpath: str = DEFAULT_OG_IMAGE_RELPATH
    og_image_alt: str = DEFAULT_OG_IMAGE_ALT
    og_image_width: int = DEFAULT_OG_IMAGE_WIDTH
    og_image_height: int = DEFAULT_OG_IMAGE_HEIGHT
    keywords: tuple[str, ...] = SITE_KEYWORDS

    def __post_init__(self) -> None:
        normalized = normalize_base_url(self.base_url)
        object.__setattr__(self, "base_url", normalized)
        if self.is_placeholder_base_url is None:
            object.__setattr__(self, "is_placeholder_base_url", is_placeholder_url(normalized))

    def abs_url(self, rel_path: str = "") -> str:
        """Join a site-relative path cleanly onto base_url with no double or missing slashes."""
        cleaned = rel_path.lstrip("/")
        while "//" in cleaned:
            cleaned = cleaned.replace("//", "/")
        return f"{self.base_url}{cleaned}"

    @property
    def og_image_url(self) -> str:
        return self.abs_url(self.og_image_relpath)


def make_site_config(base_url: str | None = None) -> SiteConfig:
    """Build a SiteConfig using base_url (or the default public Pages URL when omitted)."""
    if base_url is None:
        return SiteConfig()
    normalized = normalize_base_url(base_url)
    return SiteConfig(
        base_url=normalized,
        is_placeholder_base_url=is_placeholder_url(normalized),
    )
